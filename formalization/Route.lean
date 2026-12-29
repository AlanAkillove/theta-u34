import Packets
namespace Paired.Band

def sample (ph : Phase) (k : Nat) : Obs := fun u v w z =>
  (part ph (k+1) (k+1) u v w z : Int) - part ph k (k+2) u v w z

theorem sample_eq (ph : Phase) (a b c d k : Nat) :
    over a b c d (sample ph k) = phaseGap ph (a,b,c,d) (k+1) := by
  simp only [over, phaseGap, phaseCount, Nat.add_sub_cancel, sumZ_diff]
  rfl

abbrev Load := Quad Key
def axes := List.range 4
def entry (p : Load) : Nat → Key
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

def absentX (p : Load) (i : Nat) := (entry p i).1 == 0
def absentY (p : Load) (i : Nat) := (entry p i).2 == 0
def covered (u : Key) : Prop := 0 < u.1 + u.2
def valid (p : Load) : Prop := ∀ i ∈ axes, covered (entry p i)

theorem valid_make (u v w z : Key) (a : covered u) (b : covered v)
    (c : covered w) (d : covered z) : valid (u,v,w,z) := by
  intro i _
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | _+3 => exact d

theorem positive_congr (n : Nat) (f g : Key → Int)
    (h : ∀ p, covered p → f p = g p) : sumZ (n+2) f = sumZ (n+2) g := by
  unfold sumZ
  congr 1
  apply List.map_congr_left
  intro w hw
  apply h
  rw [mem_words] at hw
  have := sizes w
  simp only [covered,label]
  omega

def tab (f : Nat → Bool) : Mask := (f 0,f 1,f 2,f 3)
def firstMiss (p : Load) : Nat :=
  ((axes.filter fun i => absentX p i || absentY p i).headD 0)

theorem first_mem (p : Load) : firstMiss p ∈ axes := by
  unfold firstMiss
  generalize h : axes.filter _ = xs
  cases xs with
  | nil => exact List.mem_range.mpr (by decide : 0 < 4)
  | cons i xs =>
    have e : i ∈ axes.filter (fun j => absentX p j || absentY p j) := by simp [h]
    exact (List.mem_filter.mp e).1

def multiplicity (p : Load) :=
  (axes.filter (absentX p)).length * (axes.filter (absentY p)).length

theorem disjoint_count (p : Load) (v : valid p) (is : List Nat)
    (sub : ∀ i ∈ is, i ∈ axes) :
    (is.filter (absentX p)).length + (is.filter (absentY p)).length ≤ is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have lim := ih (fun j hj => sub j (by simp [hj]))
    have pos := v i (sub i (by simp))
    have dis : ¬(absentX p i = true ∧ absentY p i = true) := by
      simp only [absentX, absentY, beq_iff_eq]
      unfold covered at pos
      omega
    rw [List.filter_cons, List.filter_cons]
    split <;> split <;> simp only [List.length_cons] <;> grind

theorem bounds (p : Load) (v : valid p) : multiplicity p ≤ 4 := by
  have h := disjoint_count p v axes (fun _ e => e)
  rw [axes, List.length_range] at h
  unfold multiplicity axes
  generalize (List.filter _ _).length = a at *
  generalize (List.filter _ _).length = b at *
  by_cases ha : a ≤ 1
  · have := Nat.mul_le_mul_right b ha
    omega
  by_cases hb : b ≤ 1
  · have := Nat.mul_le_mul_left a hb
    omega
  rw [show a=2 by omega, show b=2 by omega]
  omega

theorem both_pos (u v w z : Key) (h : phase u v w z = .boundary) :
    0 < multiplicity (u,v,w,z) := by
  have miss : 0 ∈ [u.1,v.1,w.1,z.1] ∧ 0 ∈ [u.2,v.2,w.2,z.2] := by
    unfold phase at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
    grind
  unfold multiplicity
  apply Nat.mul_pos
  · rw [List.length_pos_iff]
    change List.filter _ [0,1,2,3] ≠ []
    intro empty
    have e := List.filter_eq_nil_iff.mp empty
    simp [absentX,entry] at e
    try simp at miss
    grind [entry]
  · rw [List.length_pos_iff]
    change List.filter _ [0,1,2,3] ≠ []
    intro empty
    have e := List.filter_eq_nil_iff.mp empty
    simp [absentY,entry] at e
    try simp at miss
    grind [entry]


/-- Multiplying by twelve makes every share integral. For three choices
of opposite endpoints the last unit goes to the complementary row. -/
def fee (m : Nat) (flip : Bool) : Int :=
  if flip then (if m=3 then 1 else 0) else (if m=3 then 3 else (12/m:Nat))

theorem share (m : Nat) (pos : 0 < m) (cap : m ≤ 4) :
    (m:Int) * (fee m false + fee m true) = 12 := by
  by_cases h : m=3
  · subst m; rfl
  -- The equal-direction correction has been separated. All other
  -- shares are dyadic, so already four copies clear their denominators.
  have dyadic : m ∣ 4 := by
    by_cases full : m=4
    · subst m; exact Nat.dvd_refl _
    have small : m≤2 := by omega
    have half : m ∣ 2 := by
      rcases Nat.eq_or_lt_of_le small with eq|lt
      · subst m; exact Nat.dvd_refl _
      · rw [show m=1 by omega]; exact Nat.one_dvd _
    exact Nat.dvd_trans half ⟨2,rfl⟩
  have div : m ∣ 12 := Nat.dvd_trans dyadic ⟨3,rfl⟩
  simp only [fee, h, if_false, Bool.false_eq_true, if_true, Int.add_zero]
  exact_mod_cast Nat.mul_div_cancel' div

structure Ticket where
  mask : Mask
  pay : Load → Int

def basic : Ticket := ⟨(false,false,false,false),fun _ => 12⟩
def single (i : Nat) : Ticket :=
  ⟨tab (fun j => decide (i<j)), fun p => if firstMiss p = i then 12 else 0⟩
def dual (i j : Nat) (flip : Bool) : Ticket :=
  ⟨tab (fun z => if flip then z==i || z==j else !(z==i || z==j)),
   fun p => if absentX p i && absentY p j then fee (multiplicity p) flip else 0⟩

def tickets : Phase → List Ticket
  | .inside => [basic]
  | .mixed => axes.map single
  | .boundary => axes.flatMap fun i => axes.flatMap fun j => [dual i j false,dual i j true]

theorem select_sum (is : List Nat) (i : Nat) (nd : is.Nodup) :
    (is.map fun j => if i=j then (12:Int) else 0).sum =
      if i ∈ is then 12 else 0 := by
  induction is with
  | nil => simp
  | cons a is ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nd
    by_cases e : i=a
    · subst i; simp [ih nd,ha]
    simp [ih nd,e]

theorem filtered (is : List Nat) (q : Nat → Bool) (v : Int) :
    (is.map fun i => if q i then v else 0).sum = ((is.filter q).length:Int)*v := by
  induction is with
  | nil => simp
  | cons a is ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ih]
    split <;> simp [Int.add_mul, Int.add_comm, *]

theorem dual_sum (p : Load) (i : Nat) :
    ((axes.flatMap fun j => [dual i j false,dual i j true]).map fun t => t.pay p).sum =
      if absentX p i then ((axes.filter (absentY p)).length:Int) *
        (fee (multiplicity p) false + fee (multiplicity p) true) else 0 := by
  rw [sum_flat]
  by_cases h : absentX p i = true
  · rw [if_pos h, ← filtered]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [dual,h]
    split <;> simp
  · simp [dual,h]
    rfl

theorem total_fee (ph : Phase) (u v w z : Key) (hv : valid (u,v,w,z))
    (act : phase u v w z = ph) :
    ((tickets ph).map fun t => t.pay (u,v,w,z)).sum = 12 := by
  cases ph with
  | inside => rfl
  | mixed =>
    simp only [tickets, List.map_map, Function.comp_def, single]
    rw [select_sum axes _ List.nodup_range, if_pos (first_mem _)]
  | boundary =>
    rw [tickets, sum_flat]
    simp only [dual_sum]
    rw [filtered, ← Int.mul_assoc, ← Int.natCast_mul]
    exact share _ (both_pos u v w z act) (bounds _ hv)

#print axioms total_fee


def charge (ph : Phase) (k : Nat) (t : Ticket) : Obs := fun u v w z =>
  t.pay (u,v,w,z) * sample ph k u v w z

def assigned (ph : Phase) (k : Nat) (p : Cells) : Int :=
  ((tickets ph).map fun t => cell t.mask (charge ph k t) p).sum

theorem sum_times {A : Type} (xs : List A) (f : A → Int) (x : Int) :
    (xs.map fun i => f i * x).sum = (xs.map f).sum * x := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.add_mul]

theorem charges (ph : Phase) (k : Nat) (u v w z : Key) (hv : valid (u,v,w,z)) :
    ((tickets ph).map fun t => charge ph k t u v w z).sum =
      12 * sample ph k u v w z := by
  unfold charge
  rw [sum_times]
  by_cases h : phase u v w z = ph
  · rw [total_fee ph u v w z hv h]
  · simp [sample,part,h]

theorem swap_sum {A B : Type} (xs : List A) (ys : List B) (f : A → B → Int) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  have lin : Additive (fun g : A → Int => (xs.map g).sum) := by
    constructor
    · induction xs <;> simp_all
    intro g h
    induction xs <;> simp_all <;> omega
  exact (distribute lin ys (fun b a => f a b)).symm

theorem commute_Z {A : Type} (xs : List A) (n : Nat) (f : A → Key → Int) :
    (xs.map fun a => sumZ n (f a)).sum =
      sumZ n (fun x => (xs.map fun a => f a x).sum) :=
  distribute (sumZ_linear n) xs f

theorem scale_Z (n : Nat) (f : Key → Int) (x : Int) :
    x * sumZ n f = sumZ n (fun p => x * f p) := by
  unfold sumZ
  rw [Int.mul_comm, ← sum_times]
  simp only [Int.mul_comm x]

theorem route_eq (ph : Phase) (a b c d k : Nat) :
    ((grid a b c d).map (assigned ph k)).sum =
      12 * phaseGap ph (a+2,b+2,c+2,d+2) (k+1) := by
  unfold assigned
  rw [swap_sum, ← sample_eq]
  simp only [grid_eq, over, commute_Z, scale_Z]
  apply positive_congr
  intro u hu
  apply positive_congr
  intro v hv
  apply positive_congr
  intro w hw
  apply positive_congr
  intro z hz
  exact charges ph k u v w z (valid_make _ _ _ _ hu hv hw hz)

#print axioms route_eq

end Paired.Band
