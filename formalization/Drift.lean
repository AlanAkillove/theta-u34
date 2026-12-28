import Scaled
namespace Paired.Band
namespace Critical

/-- Dividing the cubic by the square of its argument gives a function
with slope at least three. All comparisons are cross-multiplied. -/
theorem slope_lower (x z d : Int) (hx : 0≤x) (hz : x≤z) (hd : 0≤d) :
    cubic x d*z^2 + 3*(z-x)*x^2*z^2 ≤ cubic z d*x^2 := by
  have p := Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (m:=2) hd) hx) (show 0≤z by omega)
  have q := Int.mul_nonneg (Int.pow_nonneg (m:=3) hd) (show 0≤x+z by omega)
  have e := Int.mul_nonneg (show 0≤z-x by omega)
    (show 0≤9*(d^2*x*z)+2*(d^3*(x+z)) by omega)
  have eq : cubic z d*x^2 = cubic x d*z^2 + 3*(z-x)*x^2*z^2 +
      (z-x)*(9*(d^2*x*z)+2*(d^3*(x+z))) := by unfold cubic; grind
  omega

theorem beyond (x d : Int) (hx : 0≤x) (hd : 0<d) (h : cubic x d > 0) : 8*d<x := by
  have e : cubic (8*d) d = -74*d^3 := by unfold cubic; grind
  apply Int.lt_of_not_ge
  intro le
  have p := slope_lower x (8*d) d hx le (by omega)
  have q := Int.mul_pos h (Int.pow_pos (m:=2) (show 0<8*d by omega))
  have r := Int.mul_nonneg (Int.mul_nonneg (show 0≤3*(8*d-x) by omega)
    (Int.pow_nonneg (m:=2) hx)) (Int.pow_nonneg (m:=2) (show 0≤8*d by omega))
  have t := Int.mul_nonpos_of_nonpos_of_nonneg
    (show cubic (8*d) d≤0 by have := Int.pow_pos (m:=3) hd; omega) (Int.pow_nonneg (m:=2) hx)
  omega

theorem cubic_above (x z d : Int) (hx : 0≤x) (hz : x≤z) (hd : 0<d) (h : 0<cubic x d) :
    0 < cubic z d := by
  have b := beyond x d hx hd h
  have p := slope_lower x z d hx hz (by omega)
  have q := Int.mul_pos h (Int.pow_pos (m:=2) (show 0<z by omega))
  have r := Int.mul_nonneg (Int.mul_nonneg (show 0≤3*(z-x) by omega)
    (Int.pow_nonneg (m:=2) hx)) (Int.pow_nonneg (m:=2) (show 0≤z by omega))
  exact Int.pos_of_mul_pos_left (show 0<cubic z d*x^2 by omega) (Int.pow_pos (by omega))

theorem necessary (x : Int) (y : Nat) (hx : 0≤x) (h : score x y<0) : 0<cubic x (y+1) := by
  have p := rem_pos x y hx
  unfold score at h
  apply Int.lt_of_not_ge
  intro t
  have := Int.mul_nonpos_of_nonneg_of_nonpos
    (Int.mul_nonneg (show 0≤6*((y:Int)+1) by omega) (Int.pow_nonneg (m:=6) hx)) t
  omega

theorem persists (x z : Int) (y : Nat) (hx : 0≤x) (xz : x≤z) (loss : score x y<0) :
    score z y<0 := by
  let d := (y:Int)+1
  have h : 0<x := by
    have := beyond x d hx (by unfold d; omega) (necessary x y hx loss)
    unfold d at this; omega
  have p := rem_scales y x z h xz
  have q := slope_lower x z d hx xz (by unfold d; omega)
  have r := Int.mul_nonneg (Int.mul_nonneg (show 0≤3*(z-x) by omega)
    (Int.pow_nonneg (m:=2) hx)) (Int.pow_nonneg (m:=2) (show 0≤z by omega))
  have m := Int.mul_le_mul_of_nonneg_left (show cubic x d*z^2≤cubic z d*x^2 by omega)
    (Int.mul_nonneg (Int.mul_nonneg (show 0≤6*d by unfold d; omega)
      (Int.pow_nonneg (m:=6) hx)) (Int.pow_nonneg (m:=6) (show 0≤z by omega)))
  have e : score z y*x^8 ≤ score x y*z^8 := by
    change rem z y * x^8 ≤ rem x y * z^8 at p
    have eq : score z y*x^8 - score x y*z^8 =
        (rem z y*x^8-rem x y*z^8) +
        (6*d*x^6*z^6*(cubic x d*z^2)-6*d*x^6*z^6*(cubic z d*x^2)) := by
      unfold score d; grind
    omega
  have n := Int.mul_neg_of_neg_of_pos loss (Int.pow_pos (m:=8) (show 0<z by omega))
  exact Int.neg_of_mul_neg_left (show score z y*x^8 < 0 by omega) (Int.pow_pos (by omega))

#print axioms persists
end Critical
end Paired.Band
