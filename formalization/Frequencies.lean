import Sharp
namespace Paired.Band.Critical

theorem initial : threshold 1=26 ∧ threshold 2=33 ∧ threshold 3=41 := by
  rw [← compute_correct 1 (by decide),← compute_correct 2 (by decide),
      ← compute_correct 3 (by decide)]
  decide +kernel

theorem increments (d : Nat) (hd : 2≤d) :
    threshold (d+1)=threshold d+8 ∨ threshold (d+1)=threshold d+9 := by
  by_cases h : d=2
  · subst d; left; change threshold 3=threshold 2+8; have := initial; omega
  exact sharp_step d (by omega)

/-- Count nine-steps over an interval of m transitions, starting at d. -/
noncomputable def nines (d : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => nines d m + if threshold (d+m+1)=threshold (d+m)+9 then 1 else 0

theorem telescope (d m : Nat) (hd : 2≤d) :
    threshold (d+m)=threshold d+8*m+nines d m := by
  induction m with
  | zero => simp [nines]
  | succ m ih =>
    rw [nines,← Nat.add_assoc d m 1]
    have := increments (d+m) (by omega)
    split <;> omega

theorem two_offsets (d : Nat) (hd : 2≤d) :
    threshold d=rootFloor d+16 ∨ threshold d=rootFloor d+17 := by
  by_cases h : d=2
  · subst d
    have := initial
    have := floor_range 2 (by decide)
    omega
  exact offsets d (by omega)

/-- Every interval has bounded discrepancy, uniformly in the starting point. -/
theorem discrepancy (d m : Nat) (hd : 2≤d) (hm : 0<m) :
    rootFloor m≤8*m+nines d m+1 ∧ 8*m+nines d m≤rootFloor m+2 := by
  have l := floor_compare d (d+m) (by omega) (by omega)
  have u := floor_compare (d+m) d (by omega) (by omega)
  have a := floor_compare m (d+m) hm (by omega)
  have b := floor_compare (d+m) m (by omega) hm
  have lo : rootFloor d+rootFloor m≤rootFloor (d+m) := by
    apply Nat.le_of_not_gt
    intro h
    have e := Nat.mul_le_mul_right (d+m) (show rootFloor (d+m)+1≤rootFloor d+rootFloor m by omega)
    rw [Nat.mul_add (rootFloor (d+m)+1),Nat.add_mul (rootFloor d)] at e
    omega
  have hi : rootFloor (d+m)≤rootFloor d+rootFloor m+1 := by
    apply Nat.le_of_not_gt
    intro h
    have e := Nat.mul_le_mul_right (d+m) (show (rootFloor d+1)+(rootFloor m+1)≤rootFloor (d+m) by omega)
    rw [Nat.add_mul (rootFloor d+1),Nat.mul_add (rootFloor (d+m))] at e
    omega
  have := telescope d m hd
  have := two_offsets d hd
  have := two_offsets (d+m) (by omega)
  omega

/-- The first and last thirds of the rotation phase force the offset.
The middle third is decided by a single sign comparison. -/
theorem phase (d : Nat) (hd : 3≤d) :
    (rootFloor (3*d)=3*rootFloor d → threshold d=rootFloor d+16) ∧
    (rootFloor (3*d)=3*rootFloor d+2 → threshold d=rootFloor d+17) ∧
    (threshold d=rootFloor d+16 ↔ score ((rootFloor d:Int)+15) (d-1)<0) := by
  have := thirds d hd
  have := offsets d hd
  have := (threshold_spec d (by omega)).2 (rootFloor d+16) (by omega)
  have e := score_gap (rootFloor d+16) d (by omega) (by omega)
  rw [show (↑(rootFloor d+16:Nat):Int)-1=(rootFloor d:Int)+15 by omega] at e
  omega

#print axioms initial
#print axioms increments
#print axioms two_offsets
#print axioms discrepancy
#print axioms phase
end Paired.Band.Critical
