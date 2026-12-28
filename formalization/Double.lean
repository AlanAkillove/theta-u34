import TwoFaces
namespace Paired.Band

/-- A two-boundary pair has no single occupancies. -/
theorem boundary_sample (u v w z : Key) (k : Nat)
    (hx : 0 ∈ xs4 u v w z) (hy : 0 ∈ ys4 u v w z) :
    sample .boundary k u v w z = restricted (xs4 u v w z) (ys4 u v w z) k := by
  have eq : phase u v w z = .boundary := by
    unfold xs4 at hx
    unfold ys4 at hy
    simp only [phase,Bool.and_eq_true,List.contains_iff_mem,hx,hy,and_self,if_true]
  simp only [sample,part,eq,if_true,indicator_mul]
  let xs := xs4 u v w z
  let ys := ys4 u v w z
  change ((hit (k+1) xs * hit (k+1) ys : Nat) : Int) -
    ((hit k xs * hit (k+2) ys : Nat) : Int) = restricted xs ys k
  rw [missing_hit xs rfl hx,missing_hit xs rfl hx,missing_hit ys rfl hy,missing_hit ys rfl hy]
  by_cases a : 1 ∈ xs
  · simp [restricted,a]
  by_cases b : 1 ∈ ys
  · simp [restricted,b]
  simp only [restricted,a,b,false_or,if_false,pair_eval]

def blank (x : Nat) := if x=0 then 1 else 0

theorem miss_count (u v w z : Key) :
    multiplicity (u,v,w,z) =
      (blank u.1 + blank v.1 + blank w.1 + blank z.1) *
      (blank u.2 + blank v.2 + blank w.2 + blank z.2) := by
  have filt (f : Nat → Bool) (a : Nat) (l : List Nat) :
      ((a::l).filter f).length = (if f a then 1 else 0) + (l.filter f).length := by
    rw [List.filter_cons]
    split <;> simp [Nat.add_comm]
  simp only [multiplicity,show axes=[0,1,2,3] by rfl, filt, List.filter_nil,
    List.length_nil, Nat.add_zero, absentX, absentY, entry,beq_iff_eq,blank,Nat.add_assoc]

def halves (p : Key) : Int := if p.1=0 ∨ p.2=0 then 1 else 2
def extra (w z : Key) : Int :=
  if (w.1=0 ∧ z.1=0) ∨ (w.2=0 ∧ z.2=0) then 1 else 0

/-- The two passive endpoints account for the quarter shares.
When they point in the same direction there is one extra twelfth. -/
theorem split_fee (w z : Key) (hw : covered w) (hz : covered z) (flip : Bool) :
    fee ((1+blank w.1+blank z.1)*(1+blank w.2+blank z.2)) flip =
      if flip then extra w z else 3 * halves w * halves z := by
  have occ (p : Key) (h : covered p) :
      (p.1 ≠ 0 ∧ p.2 ≠ 0) ∨ (p.1=0 ∧ p.2≠0) ∨ (p.2=0 ∧ p.1≠0) := by
    unfold covered at h
    omega
  rcases occ w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases occ z hz with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;>
      simp [blank,halves,extra,a,b,c,d,fee] <;> split <;> rfl

def pairObs (flip : Bool) (f : Test) : Obs := fun u v w z =>
  if u.1=0 ∧ v.2=0 then
    (if flip then extra w z else 3 * halves w * halves z) *
    (if 1 ∈ xs4 u v w z ∨ 1 ∈ ys4 u v w z then 0
      else f (excess (xs4 u v w z)) (excess (ys4 u v w z)))
  else 0

theorem focus_pair (u v w z : Key) (hu : covered u) (hv : covered v)
    (hw : covered w) (hz : covered z) (k : Nat) (flip : Bool) :
    charge .boundary k (dual 0 1 flip) u v w z = pairObs flip (test k) u v w z := by
  simp only [charge,dual,absentX,absentY,entry,Bool.and_eq_true,beq_iff_eq,pairObs]
  split
  next h =>
    obtain ⟨a,b⟩ := h
    have u' : u.2 ≠ 0 := by unfold covered at hu; omega
    have v' : v.1 ≠ 0 := by unfold covered at hv; omega
    rw [boundary_sample _ _ _ _ k (by simp [xs4,a]) (by simp [ys4,b]),miss_count]
    rw [show blank u.1=1 by simp [blank,a],show blank v.1=0 by simp [blank,v'],
      show blank u.2=0 by simp [blank,u'],show blank v.2=1 by simp [blank,b]]
    rw [split_fee w z hw hz]
    rfl
  next => simp

#print axioms focus_pair


theorem read_sub (p : Packet) (s : Bool) (f g : Key → Int) :
    p.read s (fun q => f q - g q) = p.read s f - p.read s g := by
  have e := read_add p s (fun q => f q - g q) g
  rw [show (fun q => f q - g q + g q) = f from funext fun q => Int.sub_add_cancel _ _] at e
  omega

theorem cell_congr (p : Cells) (s : Mask) (f g : Obs)
    (h : ∀ u v w z, covered u → covered v → covered w → covered z →
      f u v w z = g u v w z) : cell s f p = cell s g p := by
  have e : cell s (fun u v w z => f u v w z - g u v w z) p = 0 := by
    apply read_zero
    intro u hu
    apply read_zero
    intro v hv
    apply read_zero
    intro w hw
    apply read_zero
    intro z hz
    dsimp only
    rw [h _ _ _ _ hu.1 hv.1 hw.1 hz.1,Int.sub_self]
  unfold cell at *
  simp only [read_sub] at e
  omega

theorem read_exchange (p q : Packet) (s t : Bool) (f : Key → Key → Int) :
    p.read s (fun a => q.read t (f a)) = q.read t (fun b => p.read s (fun a => f a b)) := by
  have aux (m x y : Nat) :
      line m (fun i j => q.read t (f (i,j))) x y =
      q.read t (fun b => line m (fun i j => f (i,j) b) x y) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [head,ih]
      simp only [head,read_add]
  have diag (m x : Nat) :
      diagonal x m (fun a => q.read t (f a)) =
      q.read t (fun b => diagonal x m (fun a => f a b)) := aux m x x
  cases p <;> cases s <;> simp only [Packet.read.eq_1,Packet.read.eq_2,Packet.read.eq_3,diag,tips,if_true, Bool.false_eq_true,if_false,
    read_add,read_scale, Int.add_zero]

theorem dual_diag (p : Cells) (i k : Nat) (f : Bool) :
    cell (dual i i f).mask (charge .boundary k (dual i i f)) p = 0 := by
  have h : cell (dual i i f).mask (fun _ _ _ _ => 0) p = 0 := by
    unfold cell
    simp only [show ∀ (p : Packet) s, p.read s (fun _ => 0) = 0 from fun p s => (p.linear s).1]
  rw [← h]
  apply cell_congr
  intro u v w z hu hv hw hz
  have pos : covered (entry (u,v,w,z) i) := by
    match i with
    | 0 => exact hu
    | 1 => exact hv
    | 2 => exact hw
    | _+3 => exact hz
  have no : ¬ (absentX (u,v,w,z) i = true ∧ absentY (u,v,w,z) i = true) := by
    simp only [absentX,absentY,beq_iff_eq]
    unfold covered at pos
    omega
  simp [charge,dual,no]


def raw (k : Nat) (flip : Bool) (a b : Key) (p : Load) :=
  if a.1 = 0 ∧ b.2 = 0 then fee (multiplicity p) flip *
    restricted (xs4 p.1 p.2.1 p.2.2.1 p.2.2.2) (ys4 p.1 p.2.1 p.2.2.1 p.2.2.2) k
  else 0

theorem raw_eq (k i j : Nat) (flip : Bool) (u v w z : Key) :
    charge .boundary k (dual i j flip) u v w z =
    raw k flip (entry (u,v,w,z) i) (entry (u,v,w,z) j) (u,v,w,z) := by
  simp only [charge,dual,Bool.and_eq_true,absentX,absentY,beq_iff_eq,raw]
  split
  next h =>
    have x : 0 ∈ xs4 u v w z := by
      have e := h.1
      match i with
      | 0 | 1 | 2 | _+3 => simp [xs4,entry] at *; grind
    have y : 0 ∈ ys4 u v w z := by
      have e := h.2
      match j with
      | 0 | 1 | 2 | _+3 => simp [ys4,entry] at *; grind
    rw [boundary_sample _ _ _ _ k x y]
  next => simp

theorem raw_formula (k : Nat) (flip : Bool) (a b u v w z : Key) :
    raw k flip a b (u,v,w,z) =
    if a.1 = 0 ∧ b.2 = 0 then
      fee ((blank u.1+blank v.1+blank w.1+blank z.1)*
        (blank u.2+blank v.2+blank w.2+blank z.2)) flip *
      (if (1=u.1 ∨ 1=v.1 ∨ 1=w.1 ∨ 1=z.1) ∨ (1=u.2 ∨ 1=v.2 ∨ 1=w.2 ∨ 1=z.2)
        then 0 else test k (u.1-1+(v.1-1)+(w.1-1)+(z.1-1)) (u.2-1+(v.2-1)+(w.2-1)+(z.2-1)))
    else 0 := by
  simp only [raw,miss_count,restricted,xs4,ys4,excess,List.mem_cons,List.not_mem_nil,
    or_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

def onePair (k : Nat) (f : Bool) (a b c d : Packet) :=
  cell (f,f,!f,!f) (charge .boundary k (dual 0 1 f)) (a,b,c,d)

def directedPair (k i j : Nat) (f : Bool) (a b c d : Packet) :=
  cell (dual i j f).mask (charge .boundary k (dual i j f)) (a,b,c,d)

theorem first_pair (k : Nat) (f : Bool) (a b c d : Packet) :
    directedPair k 0 1 f a b c d = onePair k f a b c d := by
  cases f <;> rfl

end Paired.Band
