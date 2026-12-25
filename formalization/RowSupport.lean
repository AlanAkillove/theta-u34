import RowInterior
namespace Paired.Band

/-- A packet without a primary endpoint only contributes positive
occupancies when selected on the low mask. -/
def pure : Packet → Prop
  | .low _ => False
  | _ => True

def allowed (p : Packet) (l : Bool) (q : Key) :=
  covered q ∧ (pure p → l = false → 0 < q.1 ∧ 0 < q.2)

theorem diag_zero (n x y : Nat) (f : Key → Int)
    (h : ∀ a b, x ≤ a → y ≤ b → f (a,b) = 0) :
    line n (fun a b => f (a,b)) x y = 0 := by
  induction n generalizing x with
  | zero => exact h _ _ (by omega) (by omega)
  | succ n ih =>
    rw [head, h x (y+n+1) (by omega) (by omega), ih (x+1) (by
      intro a b ha hb; exact h a b (by omega) hb)]
    rfl

theorem read_zero (p : Packet) (l : Bool) (f : Key → Int)
    (h : ∀ q, allowed p l q → f q = 0) : p.read l f = 0 := by
  have diag (n x : Nat) (pos : 0 < x) : diagonal x n f = 0 := by
    apply diag_zero
    intro a b ha hb
    apply h
    simp only [allowed,covered]
    omega
  have ends (n : Nat) (ok : ¬pure p ∨ l = true) : tips n f = 0 := by
    unfold tips
    rw [h (0,n+2), h (n+2,0)] <;> simp [allowed,covered] <;> grind
  cases p with
  | low n =>
    rw [Packet.read,diag _ 1 (by decide),ends n (Or.inl (by simp [pure]))]
    simp
  | high n =>
    rw [Packet.read,diag _ 1 (by decide)]
    split
    · rename_i e; simp [ends n (Or.inr e)]
    · simp
  | inner r =>
    rw [Packet.read,diag _ _ (by omega)]

def clean (p : Cells) := pure p.1 ∧ pure p.2.1 ∧ pure p.2.2.1 ∧ pure p.2.2.2

def fits (t : Ticket) (q : Load) := ∀ i ∈ axes, (absentX q i || absentY q i) = true →
    (match i with | 0 => t.mask.1 | 1 => t.mask.2.1 | 2 => t.mask.2.2.1 | _ => t.mask.2.2.2) = true

theorem tab_fits (t : Ticket) (q : Load) (h : fits t q)
    (f : Nat → Bool) (e : t.mask = tab f) (i : Nat) (hi : i ∈ axes)
    (m : (absentX q i || absentY q i) = true) : f i = true := by
  have g := h i hi m
  rw [e] at g
  have lt := List.mem_range.mp hi
  change i < 4 at lt
  match i with
  | 0 | 1 | 2 | 3 => exact g
  | _+4 => omega

theorem fit_cell (p : Cells) (t : Ticket) (f : Obs) (cleanP : clean p)
    (h : ∀ u v w z, valid (u,v,w,z) → fits t (u,v,w,z) → f u v w z = 0) :
    cell t.mask f p = 0 := by
  apply read_zero
  intro u hu
  apply read_zero
  intro v hv
  apply read_zero
  intro w hw
  apply read_zero
  intro z hz
  apply h _ _ _ _ (valid_make _ _ _ _ hu.1 hv.1 hw.1 hz.1)
  intro i _ miss
  obtain ⟨a,b,c,d⟩ := cleanP
  have a' := hu.2 a
  have b' := hv.2 b
  have c' := hw.2 c
  have d' := hz.2 d
  match i with
  | 0 | 1 | 2 | _+3 =>
    simp only [absentX,absentY,entry,Bool.or_eq_true,beq_iff_eq] at miss
    grind


theorem first_actual (u v w z : Key) (h : phase u v w z = .mixed) :
    let p : Load := (u,v,w,z)
    (absentX p (firstMiss p) || absentY p (firstMiss p)) = true := by
  let p : Load := (u,v,w,z)
  let g := fun i => absentX p i || absentY p i
  have ne : axes.filter g ≠ [] := by
    intro e
    have m := List.filter_eq_nil_iff.mp e
    change ∀ i ∈ [0,1,2,3], g i ≠ true at m
    simp [g,p,absentX,absentY,entry] at m
    simp [phase] at h
    grind
  change g ((axes.filter g).headD 0) = true
  have mem : (axes.filter g).headD 0 ∈ axes.filter g := by
    generalize axes.filter g = l at *
    cases l <;> simp_all
  exact (List.mem_filter.mp mem).2

theorem no_single (k i : Nat) (p : Cells) (hp : clean p) :
    cell (single i).mask (charge .mixed k (single i)) p = 0 := by
  apply fit_cell p _ _ hp
  intro u v w z _ fit
  by_cases h : phase u v w z = .mixed
  · have a := tab_fits _ _ fit (fun j => decide (i<j)) rfl _ (first_mem _)
      (first_actual u v w z h)
    have ne : firstMiss (u,v,w,z) ≠ i := Nat.ne_of_gt (of_decide_eq_true a)
    simp [charge, single, ne]
  · simp [charge, sample, part, h]

theorem filter_single (q : Nat → Bool) (i : Nat)
    (one : ∀ j ∈ axes, q j = true → j=i) : (axes.filter q).length ≤ 1 := by
  have sub : axes.filter q ⊆ [i] := by
    intro j hj
    obtain ⟨hj,h⟩ := List.mem_filter.mp hj
    simp [one j hj h]
  have nd : (axes.filter q).Nodup := List.nodup_range.filter _
  generalize axes.filter q = l at *
  match l with
  | [] | [_] => simp
  | a::b::l =>
    have h := sub (show a ∈ a::b::l by simp)
    have g := sub (show b ∈ a::b::l by simp)
    simp at h g nd
    grind

theorem flip_impossible (p : Load) (i j : Nat) (v : valid p)
    (x : absentX p i = true) (y : absentY p j = true) (h : fits (dual i j true) p) :
    multiplicity p ≠ 3 := by
  have bound (n : Nat) (hn : n ∈ axes)
      (miss : (absentX p n || absentY p n) = true) : n=i ∨ n=j := by
    have e := tab_fits _ _ h (fun z => z==i || z==j) rfl n hn miss
    simpa using e
  have dis (n : Nat) (hn : n ∈ axes) : ¬ (absentX p n = true ∧ absentY p n = true) := by
    have e := v n hn
    simp only [absentX,absentY,beq_iff_eq]
    unfold covered at e
    omega
  have a := filter_single (absentX p) i (by
    intro n hn e
    exact (bound n hn (by simp [e])).resolve_right (fun eq => dis n hn ⟨e,eq.symm ▸ y⟩))
  have b := filter_single (absentY p) j (by
    intro n hn e
    exact (bound n hn (by simp [e])).resolve_left (fun eq => dis n hn ⟨eq.symm ▸ x,e⟩))
  have le := Nat.mul_le_mul a b
  unfold multiplicity
  omega

theorem no_dual (k i j : Nat) (hi : i ∈ axes) (flip : Bool) (p : Cells) (hp : clean p) :
    cell (dual i j flip).mask (charge .boundary k (dual i j flip)) p = 0 := by
  apply fit_cell p _ _ hp
  intro u v w z ok fit
  suffices h : (dual i j flip).pay (u,v,w,z) = 0 by simp [charge,h]
  let q : Load := (u,v,w,z)
  unfold dual
  simp only [Bool.and_eq_true]
  split
  next h =>
    cases flip with
    | false =>
      have e := tab_fits _ _ fit (fun n => !(n==i || n==j)) rfl i hi (by simp [h.1])
      simp at e
    | true => simp [fee]; exact flip_impossible q i j ok h.1 h.2 fit
  next => rfl


theorem map_vanish {A : Type} (xs : List A) (f : A → Int)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem clean_pair (k : Nat) (p : Cells) (hp : clean p) :
    assigned .mixed k p = 0 ∧ assigned .boundary k p = 0 := by
  constructor
  · simp only [assigned, tickets, List.map_map, Function.comp_def]
    exact map_vanish _ _ (fun i _ => no_single k i p hp)
  · simp only [assigned,tickets,sum_flat]
    apply map_vanish
    intro i hi
    apply map_vanish
    intro j _
    simp [no_dual k i j hi false p hp,no_dual k i j hi true p hp]

def interiorOnly (a b c d : Nat) (r : Profile) :=
  a ≠ r.1 ∧ b ≠ r.2.1 ∧ c ≠ r.2.2.1 ∧ d ≠ r.2.2.2

theorem pure_of_ne {n : Nat} {p : Packet} (h : p ∈ packets n)
    (ne : n ≠ degree p) : pure p := by
  simp only [packets,List.mem_cons,List.mem_map] at h
  rcases h with rfl|rfl|⟨r,_,rfl⟩
  · exact False.elim (ne rfl)
  · trivial
  · trivial

theorem interior_row (a b c d k : Nat) (r : Profile) (h : interiorOnly a b c d r) :
    Central.Covered (row (grid a b c d) k r) := by
  have zero (p : Cells) (hp : p ∈ (grid a b c d).filter fun q => address q == r) :
      assigned .mixed k p = 0 ∧ assigned .boundary k p = 0 := by
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hp
    rw [beq_iff_eq] at eq
    subst r
    simp only [grid,List.mem_flatMap,List.mem_map] at mem
    obtain ⟨u,hu,v,hv,w,hw,z,hz,rfl⟩ := mem
    exact clean_pair k _ ⟨pure_of_ne hu h.1,pure_of_ne hv h.2.1,
      pure_of_ne hw h.2.2.1,pure_of_ne hz h.2.2.2⟩
  have i := row_pos (grid a b c d) k r
  have m : (row (grid a b c d) k r).mixed = 0 :=
    map_vanish _ _ fun p hp => (zero p hp).1
  have b' : (row (grid a b c d) k r).boundary = 0 :=
    map_vanish _ _ fun p hp => (zero p hp).2
  exact .exceptional (by omega) (by omega)

#print axioms clean_pair
#print axioms interior_row

end Paired.Band
