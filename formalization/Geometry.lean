import Heron
namespace Paired.Band.Critical.Geometry

/-- Homogenize the three counts with a variable of weight one. -/
def H1 (x y m h : Int) := 24*m+h^2*(12*x^2-12*x*h-24*y)
def H2 (x y z m h : Int) := (12*x-36*h)*m+h*(4*x^3*h-12*x^2*h^2-
  18*x*y*h+8*x*h^3+6*y^2+30*y*h^2+(30*h-12*x)*z)
def H3 (x y z m h : Int) := (4*x^2-11*x*h-8*y+20*h^2)*m+3*z^2+
  h^2*(x^4-6*x^3*h-6*x^2*y+11*x^2*h^2-6*x*h^3-6*y^2-30*y*h^2)+
  h*(2*x*y^2+28*x*y*h^2+(-4*x^2+33*x*h-5*y-51*h^2)*z)
def F (x y z m h : Int) := H2 x y z m h ^ 2-H1 x y m h*H3 x y z m h
def phi (x y z m : Int) := 2*m*(x^2+4*y)-3*z^2

theorem graphic (a b c d : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    576*gap a b c d = F (s a b c d) (p a b c d) (t a b c d) ((a:Int)*b*c*d) 1 := by
  rw [quadratic _ _ _ _ ha hb hc hd]
  dsimp only [A,B,C,u,v,w,q,r,F,H1,H2,H3]
  grind

theorem homogeneous (x y z m h n : Int) :
    F (n*x) (n^2*y) (n^3*z) (n^4*m) (n*h)=n^10*F x y z m h := by
  have e : H1 (n*x) (n^2*y) (n^4*m) (n*h)=n^4*H1 x y m h := by unfold H1; grind
  have g : H2 (n*x) (n^2*y) (n^3*z) (n^4*m) (n*h)=n^5*H2 x y z m h := by unfold H2; grind
  have j : H3 (n*x) (n^2*y) (n^3*z) (n^4*m) (n*h)=n^6*H3 x y z m h := by unfold H3; grind
  unfold F
  rw [e,g,j]
  grind

theorem leading_term (x y z m : Int) : F x y z m 0=24*m*phi x y z m := by
  unfold F phi H1 H2 H3
  grind

/-- The squared triple products count the maximal proper supports. -/
theorem boundary (a b c d : Int) :
    (t a b c d)^2-2*a*b*c*d*p a b c d =
    (a*b*c)^2+(a*b*d)^2+(a*c*d)^2+(b*c*d)^2 := by
  unfold t p; grind

theorem ray_section (i j k x : Int) :
    let a := i+j+k
    let b := i*j+i*k+j*k
    let c := i*j*k
    phi (a*x+1) (b*x^2+a*x) (c*x^3+b*x^2) (c*x^3) =
      x^3*(-3*c^2*x^3+2*c*(a^2+b)*x^2+3*Ray.heron (j*k) (i*k) (i*j)*x+2*c) := by
  dsimp only [phi,Ray.heron]
  grind

#print axioms graphic
#print axioms homogeneous
#print axioms leading_term
#print axioms boundary
#print axioms ray_section
end Paired.Band.Critical.Geometry

namespace Paired.Band.Critical.Ray

theorem classify (i j k d : Nat) (hi : 0<i) (hj : 0<j) (hk : 0<k) (hd : 0<d) :
    let f := profile i j k d
    ∃ p q, Ramp f p q ∧ (OneCut i j k d ↔ 0≤f p ∨ f q<0) ∧
      (Three i j k d ↔ 0≤f 1 ∧ f p<0 ∧ 0≤f q) := by
  obtain ⟨p,q,h⟩ := ramp_exists _ (profile_shape i j k d hi hj hk)
  exact ⟨p,q,h,phase_test i j k d p q hi hj hk hd h⟩

#print axioms classify
end Paired.Band.Critical.Ray
