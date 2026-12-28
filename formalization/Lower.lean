import Upper
namespace Paired.Band
namespace Critical

theorem cubic_limit (x d : Int) (hd : 0<d) (h : cubic x d ≤ 0) : 5*x<42*d := by
  apply Int.lt_of_not_ge
  intro t
  have p : 0<cubic (42*d) (5*d) := by
    rw [show cubic (42*d) (5*d)=884*d^3 by unfold cubic; grind]
    exact Int.mul_pos (by decide) (Int.pow_pos hd)
  have q := cubic_above (42*d) (5*x) (5*d) (by omega) t (by omega) p
  rw [show cubic (5*x) (5*d)=125*cubic x d by unfold cubic; grind] at q
  omega

/-- Only the three highest powers of x in the remainder are needed
for the lower bound. -/
def top (x d : Int) := (144*d+54)*x^2+(990*d^2+882*d+216)*x+
    (666*d^3+2436*d^2+1656*d+333)

theorem top_le (z : Int) (y : Nat) (hz : 0≤z) : z^6*top z (y+1) ≤ rem z y := by
  let a : Nat := y^6+9*y^5+31*y^4+51*y^3+40*y^2+12*y
  let b : Nat := 36*y^5+243*y^4+606*y^3+675*y^2+312*y+36
  let c : Nat := 36*y^5+639*y^4+2340*y^3+3474*y^2+2187*y+432
  let d : Nat := 6*y^5+834*y^4+4446*y^3+8634*y^2+7050*y+2007
  let e : Nat := 540*y^4+4608*y^3+11997*y^2+12645*y+4779
  let f : Nat := 144*y^4+2610*y^3+9702*y^2+13482*y+6489
  have eq : rem z y - z^6*top z (y+1) =
      (a:Int)+z*((b:Int)+z*((c:Int)+z*((d:Int)+z*((e:Int)+z*(f:Int))))) := by
    unfold rem top a b c d e f
    simp only [Int.natCast_pow,Int.natCast_mul,Int.natCast_add]
    grind
  apply Int.le_of_sub_nonneg
  rw [eq]
  repeat (apply Int.add_nonneg (Int.natCast_nonneg _); apply Int.mul_nonneg hz)
  exact Int.natCast_nonneg _

theorem lower (z : Int) (y : Nat) (hz : 0<z) (lim : 5*z≤42*((y:Int)+1)+70) :
    265*((y:Int)+1)*z^8≤rem z y := by
  let d := (y:Int)+1
  let u := 42*d+70
  have hd : 0<d := by unfold d; omega
  have a : 0≤990*d^2+882*d+216 := by have := Int.pow_pos (m:=2) hd; omega
  have b : 0≤666*d^3+2436*d^2+1656*d+333 := by
    have := Int.pow_pos (m:=2) hd
    have := Int.pow_pos (m:=3) hd
    omega
  let g := fun i : Int => (144*d+54)*i^2+5*(990*d^2+882*d+216)*i+
      25*(666*d^3+2436*d^2+1656*d+333)
  have gs : Scales 2 g := by
    rw [show g=(fun i => 25*(666*d^3+2436*d^2+1656*d+333)+
      i*(5*(990*d^2+882*d+216)+i*(144*d+54))) by funext i; unfold g; grind]
    apply horner_scale _ (by omega)
    apply horner_scale _ (by omega)
    apply constant_scale; omega
  have k : 265*d*u^2≤g u := by
    have eq : g u-265*d*u^2=↑(11106*y^3+9714*y^2+106190*y+456107 : Nat) := by
      unfold g u d
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
      grind
    omega
  have j := Int.le_trans (Int.mul_le_mul_of_nonneg_right k (Int.pow_nonneg (m:=2)
    (show 0≤5*z by omega))) (gs (5*z) u (by omega) lim)
  rw [Int.mul_right_comm] at j
  have q := Int.le_of_mul_le_mul_right j (Int.pow_pos (by unfold u; omega))
  rw [show g (5*z)=25*top z d by unfold g top; grind,
    show 265*d*(5*z)^2=25*(265*d*z^2) by grind] at q
  have m := Int.mul_le_mul_of_nonneg_left (show 265*d*z^2≤top z d by omega)
    (Int.pow_nonneg (m:=6) (Int.le_of_lt hz))
  rw [show z^6*(265*d*z^2)=265*d*z^8 by grind] at m
  exact Int.le_trans m (top_le z y (by omega))

theorem slope_upper (x z d : Int) (hd : 0<d) (hx : 8*d≤x) (hz : x≤z) (h : cubic x d≤0) :
    128*cubic z d ≤ 403*(z-x)*z^2 := by
  have xp : 0<x := by omega
  have zp : 0<z := by omega
  have a := Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt zp)
  have b := Int.mul_le_mul_of_nonneg_left (show 8*d≤z by omega) (Int.le_of_lt xp)
  have c := Int.mul_le_mul_of_nonneg_left (show 8*d≤z by omega) (show 0≤8*d by omega)
  have u : 64*d^2≤x*z := by
    rw [show 64*d^2=8*d*(8*d) by grind]; omega
  have v : 4*d*(x+z)≤x*z := by
    rw [show x*(8*d)=8*d*x by grind] at b
    rw [show 4*d*(x+z)=4*(d*x)+4*(d*z) by grind]
    rw [Int.mul_assoc] at a b
    omega
  have i := Int.mul_le_mul_of_nonneg_right u
    (Int.le_of_lt (Int.mul_pos xp zp))
  have j := Int.mul_le_mul_of_nonneg_left v (Int.le_of_lt (Int.pow_pos (m:=2) hd))
  have t : 128*(9*d^2*x*z+2*d^3*(x+z)) ≤ 19*x^2*z^2 := by
    have p : 64*(d^2*(x*z)) ≤ x^2*z^2 := by
      rw [show x^2*z^2=x*z*(x*z) by grind,← Int.mul_assoc]; exact i
    rw [show d^2*(4*d*(x+z))=4*(d^3*(x+z)) by grind] at j
    rw [show 9*d^2*x*z=9*(d^2*(x*z)) by grind,Int.mul_assoc 2,Int.mul_assoc 19]
    omega
  have m := Int.mul_le_mul_of_nonneg_left t (show 0≤z-x by omega)
  have n := Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt (Int.pow_pos (m:=2) zp))
  apply Int.le_of_mul_le_mul_right _ (Int.pow_pos (m:=2) xp)
  have eq : 128*cubic z d*x^2-403*(z-x)*z^2*x^2 =
      128*(cubic x d*z^2)+(z-x)*(128*(9*d^2*x*z+2*d^3*(x+z)))-(z-x)*(19*x^2*z^2) := by
    unfold cubic; grind
  omega

theorem safe_shift (x : Int) (y : Nat) (hx : 8*((y:Int)+1)≤x) (h : cubic x (y+1)≤0) :
    0 ≤ score (x+14) y := by
  let d := (y:Int)+1
  let z := x+14
  have hd : 0<d := by unfold d; omega
  have hz : 0<z := by unfold z; omega
  have b := slope_upper x z d hd hx (by unfold z; omega) h
  rw [show z-x=14 by unfold z; omega] at b
  have c : 6*cubic z d≤265*z^2 := by have := Int.pow_pos (m:=2) hz; omega
  have m := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt (Int.mul_pos hd (Int.pow_pos (m:=6) hz)))
  rw [show d*z^6*(6*cubic z d)=6*d*z^6*cubic z d by grind,
      show d*z^6*(265*z^2)=265*d*z^8 by grind] at m
  have k := cubic_limit x d hd h
  have t : 265*d*z^8≤rem z y := lower z y hz (by unfold z; change 5*(x+14)≤42*d+70; omega)
  change 0≤rem z y-6*d*z^6*cubic z d
  omega

#print axioms safe_shift

end Critical
end Paired.Band
