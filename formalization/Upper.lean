import Drift
namespace Paired.Band
namespace Critical

/-- One comparison at the left endpoint controls the whole half-line. -/
theorem endpoint_upper (y : Nat) (hy : 0<y) :
    let d := (y:Int)+1
    rem (8*d+17) y ≤ 288*d*(8*d+17)^8 := by
  let d := (y:Int)+1
  let witness : Int :=
    ↑(160432128*y^9+5892092928*y^8+85133288064*y^7+661678955471*y^6+
      3089388705057*y^5+8968678273001*y^4+15888266918697*y^3+
      15677704735166*y^2 : Nat) + 6405298769100*(y:Int)-319417958400
  have pos : 0≤witness := by unfold witness; omega
  have e : 288*d*(8*d+17)^8-rem (8*d+17) y = (witness:Int) := by
    unfold rem d witness
    simp only [Int.natCast_add,Int.natCast_pow,Int.natCast_mul]
    grind
  change rem (8*d+17) y ≤ 288*d*(8*d+17)^8
  omega

theorem upper (z : Int) (y : Nat) (hy : 0<y) (hz : 8*((y:Int)+1)+17 ≤ z) :
    rem z y ≤ 288*((y:Int)+1)*z^8 := by
  let x := 8*((y:Int)+1)+17
  have hx : 0<x := by unfold x; omega
  have b := rem_scales y x z hx hz
  have c := Int.mul_le_mul_of_nonneg_right (endpoint_upper y hy)
    (Int.pow_nonneg (m:=8) (show 0≤z by omega))
  change rem x y*z^8 ≤ 288*((y:Int)+1)*x^8*z^8 at c
  rw [Int.mul_right_comm] at c
  exact Int.le_of_mul_le_mul_right (Int.le_trans b c) (Int.pow_pos hx)

theorem sufficient (x : Int) (y : Nat) (hx : 0≤x) (h : 0<cubic x (y+1)) :
    score (x+16) y < 0 := by
  let d := (y:Int)+1
  let z := x+16
  have hd : 0<d := by unfold d; omega
  have b := beyond x d hx hd h
  have hz : 0<z := by unfold z; omega
  by_cases hy : y=0
  · subst y
    have neg : score 25 0 < 0 := by
      rw [← show ((25:Nat):Int)=25 from rfl,← score_eq]
      have e := graphic_two 26 26 26 (by decide) (by decide) (by decide)
      have f := (diagonal_negative 26 (by decide)).mpr (by decide)
      change 144*gap 26 26 26 1 < 0
      unfold gap
      rw [e]; omega
    exact persists 25 (x+16) 0 (by decide) (by unfold d at b; omega) neg
  have p := slope_lower x z d hx (by unfold z; omega) (by omega)
  have c : 48*z^2<cubic z d := by
    have h1 := Int.mul_pos h (Int.pow_pos (m:=2) hz)
    have eq : 3*(z-x)*x^2*z^2=48*z^2*x^2 := by unfold z; grind
    change 0<cubic x d*z^2 at h1
    exact Int.lt_of_mul_lt_mul_right (show 48*z^2*x^2<cubic z d*x^2 by omega) (Int.pow_nonneg hx)
  have m := Int.mul_lt_mul_of_pos_left c
    (Int.mul_pos (show 0<6*d by omega) (Int.pow_pos (m:=6) hz))
  rw [show 6*d*z^6*(48*z^2)=288*d*z^8 by grind] at m
  have t : rem z y≤288*d*z^8 := upper z y (by omega) (by unfold z d at *; omega)
  change rem z y-6*d*z^6*cubic z d<0
  omega

#print axioms sufficient
end Critical
end Paired.Band
