import Lower
namespace Paired.Band
namespace Critical

theorem first_true (P : Nat → Prop) (m : Nat) (h : P m) :
    ∃ r, P r ∧ ∀ j, j<r → ¬P j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases a : ∃ j, j<m ∧ P j
    · obtain ⟨j,hj,p⟩ := a
      exact ih j hj p
    exact ⟨m,h,fun j hj p => a ⟨j,hj,p⟩⟩

/-- Exact integer counterpart of floor(rho*d), avoiding real arithmetic. -/
def brackets (d k : Nat) :=
  cubic k d ≤ 0 ∧ 0<cubic ((k:Int)+1) d

theorem bracket_exists (d : Nat) (hd : 0<d) : ∃ k, brackets d k := by
  have m : 0<cubic (↑(9*d:Nat)) d := by
    apply Int.lt_of_not_ge
    intro h
    have := cubic_limit _ _ (show (0:Int)<d by omega) h
    omega
  obtain ⟨r,h,e⟩ := first_true (fun i => 0<cubic i d) _ m
  have b := beyond r d (by omega) (by omega) h
  cases r with
  | zero => omega
  | succ k =>
    refine ⟨k,Int.le_of_not_gt (e k (by omega)),?_⟩
    simpa only [Int.natCast_succ] using h

noncomputable def rootFloor (d : Nat) :=
  if hd : 0<d then Classical.choose (bracket_exists d hd) else 0

theorem floor_spec (d : Nat) (hd : 0<d) : brackets d (rootFloor d) := by
  rw [rootFloor,dif_pos hd]
  exact Classical.choose_spec (bracket_exists d hd)

theorem floor_range (d : Nat) (hd : 0<d) :
    8*d≤rootFloor d ∧ 5*rootFloor d<42*d := by
  obtain ⟨a,b⟩ := floor_spec d hd
  have := cubic_limit _ _ (show (0:Int)<d by omega) a
  have := beyond _ _ (by omega) (by omega) b
  omega

theorem cubic_scale (x d c : Int) : cubic (x*c) (d*c) = c^3*cubic x d := by
  unfold cubic; grind

/-- Each upper endpoint exceeds every lower endpoint after rescaling.
This characterizes the growth rate to within one unit at every scale. -/
theorem floor_compare (d e : Nat) (hd : 0<d) (he : 0<e) :
    rootFloor d*e < (rootFloor e+1)*d := by
  have a := (floor_spec d hd).1
  have b := (floor_spec e he).2
  have l : cubic ((rootFloor d:Int)*e) ((d:Int)*e)≤0 := by
    rw [cubic_scale]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.pow_nonneg (by omega)) a
  have u : 0<cubic (((rootFloor e:Int)+1)*d) ((d:Int)*e) := by
    rw [Int.mul_comm (d:Int) (e:Int),cubic_scale]
    exact Int.mul_pos (Int.pow_pos (by omega)) b
  apply Nat.lt_of_not_ge
  intro h
  have t := cubic_above _ ((rootFloor d:Int)*e) _
    (Int.mul_nonneg (by omega) (by omega))
    (by simpa only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] using Int.ofNat_le.mpr h)
    (Int.mul_pos (by omega) (by omega)) u
  omega

theorem floor_step (d : Nat) (hd : 0<d) :
    rootFloor d+8 ≤ rootFloor (d+1) ∧ rootFloor (d+1) ≤ rootFloor d+9 := by
  have u := floor_compare d (d+1) hd (by omega)
  have v := floor_compare (d+1) d (by omega) hd
  have a := floor_range d hd
  constructor
  · apply Nat.le_of_not_gt
    intro h
    have e := Nat.mul_le_mul_right d (show rootFloor (d+1)+1≤rootFloor d+8 by omega)
    rw [Nat.add_mul (rootFloor d)] at e
    rw [Nat.mul_succ] at u
    omega
  · apply Nat.le_of_not_gt
    intro h
    have e := Nat.mul_le_mul_right d (show rootFloor d+10≤rootFloor (d+1) by omega)
    rw [Nat.add_mul] at e
    rw [Nat.mul_succ,Nat.add_mul] at v
    omega

#print axioms floor_compare
#print axioms floor_step
end Critical
end Paired.Band
