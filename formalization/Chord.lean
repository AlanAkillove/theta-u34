import AllRays
namespace Paired.Band.Critical.Ray

/-- Subtracting an affine function from f(x)/x^6 changes only free coefficients. -/
theorem affine (f : Int → Int) (hf : Shape f) (k r s : Int) (hk : 0<k) :
    Shape (fun x => k*f x-(r+s*x)*x^6) := by
  obtain ⟨p,q,u,v,w,t,l,m,n,z,hz,e⟩ := hf
  refine ⟨k.toNat*p,k.toNat*q,k.toNat*u,k.toNat*v,k.toNat*w,k.toNat*t,
    k*l-r,k*m-s,k*n,k*z,Int.mul_pos hk hz,?_⟩
  intro x
  dsimp only
  rw [e]
  simp only [Int.natCast_mul,Int.toNat_of_nonneg (Int.le_of_lt hk)]
  grind

/-- Normalized values cannot rise, fall weakly, then rise.
Subtract the secant through the two middle points. -/
theorem chord (f : Int → Int) (hf : Shape f) (a b c d : Int)
    (ha : 0<a) (ab : a<b) (bc : b<c) (cd : c<d)
    (left : f a*b^6 < f b*a^6) (middle : f c*b^6 ≤ f b*c^6)
    (right : f c*d^6 < f d*c^6) : False := by
  let k := (c-b)*b^6*c^6
  let s := f c*b^6-f b*c^6
  let r := (c-b)*f b*c^6-s*b
  let g := fun x => k*f x-(r+s*x)*x^6
  have bp := Int.pow_pos (m:=6) (show 0<b by omega)
  have cp := Int.pow_pos (m:=6) (show 0<c by omega)
  have pos : 0<k := Int.mul_pos (Int.mul_pos (by omega) bp) cp
  have ns : s≤0 := by unfold s; omega
  have ga : g a<0 := by
    have e : g a=(c-b)*c^6*(f a*b^6-f b*a^6)-(a-b)*s*a^6 := by
      unfold g k r; grind
    have := Int.mul_neg_of_pos_of_neg (Int.mul_pos (show 0<c-b by omega) cp)
      (show f a*b^6-f b*a^6<0 by omega)
    have := Int.mul_nonneg (Int.mul_nonneg_of_nonpos_of_nonpos (show a-b≤0 by omega) ns)
      (Int.pow_nonneg (m:=6) (Int.le_of_lt ha))
    omega
  have gb : g b=0 := by unfold g k r; grind
  have gc : g c=0 := by unfold g k r s; grind
  have gd := weak_changes g (affine f hf k r s pos) a b c d ha ab bc cd ga
    (by omega) (by omega)
  have e : g d=(c-b)*b^6*(f d*c^6-f c*d^6)-(d-c)*s*d^6 := by
    unfold g k r s; grind
  have := Int.mul_pos (Int.mul_pos (show 0<c-b by omega) bp)
    (show 0<f d*c^6-f c*d^6 by omega)
  have := Int.mul_nonpos_of_nonpos_of_nonneg
    (Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤d-c by omega) ns)
    (Int.pow_nonneg (m:=6) (show 0≤d by omega))
  omega

#print axioms chord
end Paired.Band.Critical.Ray
