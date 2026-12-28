import Variation
namespace Paired.Band.Critical.Ray

/- The slack can be negative. It affects only powers six and seven. -/
set_option maxHeartbeats 6000000 in
theorem unrestricted (a b c d u v w : Nat)
    (hu : u+3*b=a^2) (hv : v+9*c=a*b) (hw : w+3*a*c=b^2) (hc : 0<c) :
    Shape (model a b c d) := by
  replace hu := Int.ofNat_inj.mpr hu
  replace hw := Int.ofNat_inj.mpr hw
  simp at hu hw
  have eu : (u:Int)=(a:Int)^2-3*b := by omega
  have ev : (v:Int)=(a:Int)*b-9*c := by omega
  have ew : (w:Int)=(b:Int)^2-3*a*c := by omega
  let l := 4*(a:Int)*c-(b:Int)^2
  let z := lead c d
  have hz : 0<z := Int.mul_pos (Int.mul_pos (by decide) (Int.pow_pos (by omega))) (by omega)
  have e (x : Int) : model a b c d x =
      4*(poly x a b c d u v w 0 + 18*(d:Int)^3*l*x^6*(b+x*c)) := by
    simp only [model,A,B,C,Critical.u,Critical.v,Critical.w,r,q,poly,low,topCoeff,lead,
      Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.natCast_zero,eu,ev,ew,l]
    grind
  have collect (p q r s t u' v' w' : Nat) (y j k : Int) :
      Shape (fun x => 4*((↑p+x*(↑q+x*(↑r+x*(↑s+x*(↑t+x*(↑u'+x*(↑v'+x*(w':Int)))))))+
        y*x^8-z*x^9)+18*(d:Int)^3*l*x^6*(j+x*k))) := by
    refine ⟨4*p,4*q,4*r,4*s,4*t,4*u',4*((v':Int)+18*(d:Int)^3*l*j),
      4*((w':Int)+18*(d:Int)^3*l*k),4*y,4*z,by omega,?_⟩
    intro x
    simp
    grind
  rw [funext e]
  unfold poly low
  apply collect

theorem at_most_three (i j k d p q r s : Nat) (hi : 0<i) (hj : 0<j)
    (hk : 0<k) (hd : 0<d) (hp : 0<p) (pq : p<q) (qr : q<r) (rs : r<s)
    (a : gap (i*p+1) (j*p+1) (k*p+1) d<0)
    (b : 0≤gap (i*q+1) (j*q+1) (k*q+1) d)
    (c : gap (i*r+1) (j*r+1) (k*r+1) d<0) :
    gap (i*s+1) (j*s+1) (k*s+1) d<0 := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨ha,hb,hc⟩ := newton i j k
    have shape := unrestricted _ _ _ d _ _ _ (Nat.sub_add_cancel ha) (Nat.sub_add_cancel hb)
      (Nat.sub_add_cancel hc) (Nat.mul_pos (Nat.mul_pos hi hj) hk)
    have := ray_eq i j k d p
    have := ray_eq i j k d q
    have := ray_eq i j k d r
    have := ray_eq i j k d s
    have := three_changes _ shape p q r s (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    omega

#print axioms at_most_three
end Paired.Band.Critical.Ray
