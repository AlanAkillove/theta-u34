import Threshold
namespace Paired.Band.Critical.Ray

/- a,b,c here are the three elementary symmetric functions of the speeds.
The quantities u,v,w are Newton differences. The additional slack l is
4ac-b². Only the degrees below eight require nonnegative coefficients. -/
def low (x : Int) (a b c d u v w l : Nat) : Int :=
  ↑(d^6 + 9*d^5 + 31*d^4 + 51*d^3 + 40*d^2 + 12*d : Nat) + x*(
  ↑(12*a*d^5 + 81*a*d^4 + 202*a*d^3 + 225*a*d^2 + 104*a*d + 12*a : Nat) + x*(
  ↑(12*b*d^5 + 213*b*d^4 + 780*b*d^3 + 1158*b*d^2 + 729*b*d + 144*b + 6*d^5*u + 78*d^4*u +
    264*d^3*u + 375*d^2*u + 225*d*u + 40*u : Nat) + x*(
  ↑(36*a*d^4*u + 152*a*d^3*u + 264*a*d^2*u + 202*a*d*u + 51*a*u + 6*c*d^5 + 834*c*d^4 +
    4446*c*d^3 + 8634*c*d^2 + 7050*c*d + 2007*c + 87*d^4*v + 480*d^3*v + 948*d^2*v + 783*d*v +
    225*v : Nat) + x*(
  ↑(180*a*c*d^4 + 1536*a*c*d^3 + 3999*a*c*d^2 + 4215*a*c*d + 1593*a*c + 42*b*d^4*u +
    258*b*d^3*u + 636*b*d^2*u + 678*b*d*u + 264*b*u + 9*d^4*u^2 + 36*d^4*w + 36*d^3*u^2 +
    414*d^3*w + 78*d^2*u^2 + 1221*d^2*w + 81*d*u^2 + 1383*d*w + 31*u^2 + 546*w : Nat) + x*(
  ↑(6*a*d^2*u^2 + 12*a*d*u^2 + 9*a*u^2 + 48*b*c*d^4 + 870*b*c*d^3 + 3234*b*c*d^2 + 4494*b*c*d
    + 2163*b*c + 36*b*d^3*v + 258*b*d^2*v + 468*b*d*v + 255*b*v + 24*c*d^4*u + 396*c*d^3*u +
    1116*c*d^2*u + 1398*c*d*u + 762*c*u + 24*d^3*u*v + 93*d^2*u*v + 147*d*u*v + 90*u*v : Nat) + x*(
  ↑(24*a*c*d^3*u + 123*a*c*d^2*u + 321*a*c*d*u + 279*a*c*u + 18*b*d^3*l + 57*b*d^2*w +
    6*b*d*u^2 + 267*b*d*w + 15*b*u^2 + 216*b*w + 12*c^2*d^4 + 552*c^2*d^3 + 4506*c^2*d^2 +
    8574*c^2*d + 5103*c^2 + 54*c*d^3*v + 495*c*d^2*v + 957*c*d*v + 570*c*v + 21*d^2*u*w +
    99*d*u*w + u^3 + 102*u*w : Nat) + x*(
  ↑(6*a^3*w + 384*a*c^2*d^2 + 1008*a*c^2*d + 714*a*c^2 + 72*a*c*d*v + 54*a*c*v + 24*b*c*d^2*u
    + 42*b*c*d*u + 63*b*c*u + 18*c*d^3*l + 96*c*d^2*w + 6*c*d*u^2 + 348*c*d*w + 12*c*u^2 +
    249*c*w + 24*d*v*w + 18*v*w : Nat))))))))

def topCoeff (a b c d : Int) :=
    12*a^2*c^2*d^2 - 24*a^2*c^2*d - 9*a^2*c^2 + 24*a*b^2*c*d - 12*a*b^2*c + 9*b^4 +
    12*b*c^2*d^2 + 6*b*c^2

def lead (c d : Int) := 18*c^3*(d+1)

def poly (x : Int) (a b c d u v w l : Nat) :=
  low x a b c d u v w l + topCoeff a b c d*x^8 - lead c d*x^9

def model (a b c d x : Int) :=
  let i := a*x+3+(d+1)
  let j := b*x^2+2*a*x+3+(d+1)*(a*x+3)
  let k := c*x^3+b*x^2+a*x+1+(d+1)*(b*x^2+2*a*x+3)
  let m := (d+1)*(c*x^3+b*x^2+a*x+1)
  A i j*m^2-B i j k*m+C i j k

set_option maxHeartbeats 6000000 in
theorem expansion (a b c d u v w l : Nat) (x : Int)
    (hu : u+3*b=a^2) (hv : v+9*c=a*b) (hw : w+3*a*c=b^2) (hl : l+b^2=4*a*c) :
    model a b c d x = 4*poly x a b c d u v w l := by
  replace hu := Int.ofNat_inj.mpr hu
  replace hw := Int.ofNat_inj.mpr hw
  replace hl := Int.ofNat_inj.mpr hl
  simp at hu hw hl
  have eu : (u:Int)=(a:Int)^2-3*b := by omega
  have ev : (v:Int)=(a:Int)*b-9*c := by omega
  have ew : (w:Int)=(b:Int)^2-3*a*c := by omega
  have el : (l:Int)=4*a*c-(b:Int)^2 := by omega
  simp only [model,A,B,C,Critical.u,Critical.v,Critical.w,r,q,poly,low,topCoeff,lead,
    Int.natCast_add,Int.natCast_mul,Int.natCast_pow,eu,ev,ew,el]
  grind

theorem ray_eq (i j k d x : Nat) :
    576*gap (i*x+1) (j*x+1) (k*x+1) (d+1) =
      model (↑(i+j+k:Nat)) (↑(i*j+i*k+j*k:Nat)) (↑(i*j*k:Nat)) d x := by
  rw [quadratic _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  simp only [model,s,p,t,Int.natCast_add,Int.natCast_one,Int.natCast_mul]
  grind

#print axioms expansion
#print axioms ray_eq
end Paired.Band.Critical.Ray
