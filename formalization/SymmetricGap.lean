import Obstruction
namespace Paired.Band
namespace Critical
open Theta

def s (a b c d : Int) := a+b+c+d
def p (a b c d : Int) := a*b+a*c+a*d+b*c+b*d+c*d
def t (a b c d : Int) := a*b*c+a*b*d+a*c*d+b*c*d

/-- Each pair gives the constant term and slope of 24 times a count,
as a function of the fourth elementary symmetric function. -/
def u (x y : Int) := 12*x^2-12*x-24*y
def v (x y z : Int) := 4*x^3-12*x^2-18*x*y+8*x+6*y^2+30*y+(30-12*x)*z
def w (x y z : Int) := x^4-6*x^3-6*x^2*y+11*x^2+2*x*y^2+28*x*y-6*x-6*y^2-30*y+
    3*z^2+(-4*x^2+33*x-5*y-51)*z
def r (x : Int) := 12*x-36
def q (x y : Int) := 4*x^2-11*x-8*y+20

set_option maxHeartbeats 1500000 in
theorem coefficients (a b c d : Nat) :
    let x := s a b c d
    let y := p a b c d
    let z := t a b c d
    let m := (a:Int)*b*c*d
    24*(hNat (a,b,c,d) 1 : Int)=u x y+24*m ∧
    24*(hNat (a,b,c,d) 2 : Int)=v x y z+r x*m ∧
    24*(hNat (a,b,c,d) 3 : Int)=w x y z+q x y*m := by
  obtain ⟨a2,a3,a4⟩ := falling a
  obtain ⟨b2,b3,b4⟩ := falling b
  obtain ⟨c2,c3,c4⟩ := falling c
  obtain ⟨d2,d3,d4⟩ := falling d
  simp [hNat_eq_hCoeff,hCoeff,conv4,conv2,convSum,PcoeffM,QcoeffM,FcoeffM,
    fCoeffM,choose_one_eq,Int.natCast_mul,Int.natCast_add,u,v,w,s,p,t,r,q]
  constructor
  · grind
  constructor <;> grind

#print axioms coefficients

def A (x y : Int) := r x ^ 2-24*q x y
def B (x y z : Int) := 24*w x y z+u x y*q x y-2*v x y z*r x
def C (x y z : Int) := v x y z ^ 2-u x y*w x y z
def disc (x y z : Int) := B x y z ^ 2-4*A x y*C x y z
noncomputable def gap (a b c d : Nat) := (whitney a b c d 2 : Int)^2-
  (whitney a b c d 1 : Int)*whitney a b c d 3

theorem leading (a b c d : Int) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) :
    0 < A (s a b c d) (p a b c d) := by
  have e (l m : Int) (hl : 1≤l) (hm : 1≤m) : 0≤(l-1)*(m-1) :=
    Int.mul_nonneg (by omega) (by omega)
  have h : 0≤p (a-1) (b-1) (c-1) (d-1) := by
    have := e a b ha hb
    have := e a c ha hc
    have := e a d ha hd
    have := e b c hb hc
    have := e b d hb hd
    have := e c d hc hd
    unfold p; omega
  have z : 0≤s a b c d-4 := by unfold s; omega
  have := Int.pow_nonneg (m:=2) z
  rw [show A (s a b c d) (p a b c d) =
    24*(2*(s a b c d-4)^2+15*(s a b c d-4)+14+8*p (a-1) (b-1) (c-1) (d-1)) by
      unfold A s p r q; grind]
  omega

theorem quadratic (a b c d : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    let x := s a b c d
    let y := p a b c d
    let z := t a b c d
    let m := (a:Int)*b*c*d
    576*gap a b c d = A x y*m^2-B x y z*m+C x y z := by
  obtain ⟨i,j,k⟩ := coefficients a b c d
  simp only [gap,graphic_identity a b c d _ ha hb hc hd,A,B,C]
  grind

theorem sign_test (x y z m g : Int) (pos : 0<A x y)
    (eq : 576*g=A x y*m^2-B x y z*m+C x y z) :
    g<0 ↔ (2*A x y*m-B x y z)^2 < disc x y z := by
  have e : (2*A x y*m-B x y z)^2-disc x y z=2304*A x y*g := by
    unfold disc; grind
  constructor
  · intro h
    have := Int.mul_neg_of_pos_of_neg (show 0<2304*A x y by omega) h
    omega
  · intro h
    apply Int.lt_of_not_ge
    intro k
    have := Int.mul_nonneg (show 0≤2304*A x y by omega) k
    omega

def window (a b c d : Nat) : Prop :=
  let x := s a b c d
  let y := p a b c d
  let z := t a b c d
  let m := (a:Int)*b*c*d
  (2*A x y*m-B x y z)^2 < disc x y z

theorem failure_iff (a b c d j : Nat)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (hj : 0<j) :
    whitney a b c d j ^ 2 < whitney a b c d (j-1)*whitney a b c d (j+1) ↔
    j=2 ∧ window a b c d := by
  by_cases e : j=2
  · subst j
    have l := leading a b c d (by omega) (by omega) (by omega) (by omega)
    have h : gap a b c d < 0 ↔ window a b c d :=
      sign_test _ _ _ _ _ l (quadratic a b c d ha hb hc hd)
    rw [← h,gap,← Int.natCast_pow,← Int.natCast_mul]
    simp only [Nat.reduceSub,Nat.reduceAdd,true_and]
    exact Int.ofNat_lt.symm.trans (by omega)
  · have := graphic_log_concave a b c d j ha hb hc hd hj e
    omega

#print axioms leading
#print axioms quadratic
#print axioms failure_iff

end Critical
end Paired.Band
