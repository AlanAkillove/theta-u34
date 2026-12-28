import TwoEdge
namespace Paired.Band
namespace Critical

/-- The sign of a polynomial relative to a leading monomial can be
compared without division. The scale parameter is an upper degree bound. -/
def Scales (k : Nat) (f : Int → Int) :=
  ∀ x y : Int, 0 < x → x ≤ y → f y * x^k ≤ f x * y^k

theorem powers {x y : Int} (hx : 0<x) (h : x≤y) (k : Nat) : x^k≤y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih (by omega))
      (Int.mul_le_mul_of_nonneg_left h (Int.pow_nonneg (by omega)))

theorem constant_scale (k : Nat) (b : Int) (hb : 0≤b) : Scales k (fun _ => b) :=
  fun _ _ hx h => Int.mul_le_mul_of_nonneg_left (powers hx h k) hb

theorem horner_scale {k : Nat} (a : Int) {f : Int → Int} (ha : 0≤a) (h : Scales k f) :
    Scales (k+1) (fun x => a+x*f x) := by
  intro x y hx xy
  have p := Int.mul_le_mul_of_nonneg_left (powers hx xy (k+1)) ha
  have q := Int.mul_le_mul_of_nonneg_left (h x y hx xy)
    (Int.mul_nonneg (show 0≤x by omega) (show 0≤y by omega))
  rw [Int.add_mul,Int.add_mul]
  apply Int.add_le_add p
  rw [Int.pow_succ,Int.pow_succ]
  grind

/-- The homogeneous part of degree ten in the gap is -6 d x^6 times
this cubic. Here x=n-1, and d is the actual fourth length. -/
def cubic (x d : Int) := 3*x^3-24*d*x^2-9*d^2*x-2*d^3

/-- Positive remainder in Horner form in x. The other variable is y=d-1. -/
def rem (x : Int) (y : Nat) : Int :=
  ↑(y^6+9*y^5+31*y^4+51*y^3+40*y^2+12*y : Nat) + x*(
  ↑(36*y^5+243*y^4+606*y^3+675*y^2+312*y+36 : Nat) + x*(
  ↑(36*y^5+639*y^4+2340*y^3+3474*y^2+2187*y+432 : Nat) + x*(
  ↑(6*y^5+834*y^4+4446*y^3+8634*y^2+7050*y+2007 : Nat) + x*(
  ↑(540*y^4+4608*y^3+11997*y^2+12645*y+4779 : Nat) + x*(
  ↑(144*y^4+2610*y^3+9702*y^2+13482*y+6489 : Nat) + x*(
  ↑(666*y^3+4434*y^2+8526*y+5091 : Nat) + x*(
  ↑(990*y^2+2862*y+2088 : Nat) + x*↑(144*y+198 : Nat))))))))

theorem rem_scales (y : Nat) : Scales 8 (fun x => rem x y) := by
  unfold rem
  repeat (apply horner_scale; exact Int.natCast_nonneg _)
  exact constant_scale _ _ (Int.natCast_nonneg _)

theorem rem_pos (x : Int) (y : Nat) (h : 0≤x) : 0 ≤ rem x y := by
  unfold rem
  repeat (apply Int.add_nonneg (Int.natCast_nonneg _); apply Int.mul_nonneg h)
  exact Int.natCast_nonneg _

def score (x : Int) (y : Nat) :=
  rem x y - 6*((y:Int)+1)*x^6*cubic x (y+1)

set_option maxHeartbeats 1200000 in
theorem score_eq (x y : Nat) :
    144*gap (x+1) (x+1) (x+1) (y+1) = score x y := by
  have h := quadratic (x+1) (x+1) (x+1) (y+1) (by omega) (by omega) (by omega) (by omega)
  have e : 576*gap (x+1) (x+1) (x+1) (y+1) = 4*score x y := by
    rw [h]
    simp only [A,B,C,s,p,t,r,q,u,v,w,score,rem,cubic,Int.natCast_add,Int.natCast_mul,
      Int.natCast_pow,Int.natCast_one]
    grind
  omega

#print axioms score_eq
end Critical
end Paired.Band
