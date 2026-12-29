import Moments
namespace Paired.Band.Critical.Ray

def Shape (f : Int → Int) :=
  ∃ p q r s t u : Nat, ∃ v w y z : Int, 0<z ∧ ∀ x : Int, f x =
    p+x*(q+x*(r+x*(s+x*(t+x*(u+x*(v+x*(w+x*(y-x*z))))))))

set_option maxHeartbeats 1200000 in
theorem weak_changes (f : Int → Int) (shape : Shape f)
    (a b c d : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (fa : f a<0) (fb : 0≤f b) (fc : f c≤0) : f d<0 := by
  obtain ⟨A,B,C,D,hA,hB,hC,hD,h⟩ := weights a b c d ha hab hbc hcd
  let m := moment a b c d A B C D
  obtain ⟨lo,e6,e7,e8,e9⟩ := h
  obtain ⟨p,q,r,s,t,u,v,w,y,z,hz,e⟩ := shape
  have eq : -A*f a+B*f b-C*f c+D*f d =
      (p:Int)*m 0+(q:Int)*m 1+(r:Int)*m 2+(s:Int)*m 3+(t:Int)*m 4+(u:Int)*m 5+
      v*m 6+w*m 7+y*m 8-z*m 9 := by
    rw [e,e,e,e]
    unfold m moment
    grind
  have nonpos (i k : Nat) (hk : k≤8) : (i:Int)*m k≤0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg i) (lo k hk)
  have := nonpos p 0 (by decide)
  have := nonpos q 1 (by decide)
  have := nonpos r 2 (by decide)
  have := nonpos s 3 (by decide)
  have := nonpos t 4 (by decide)
  have := nonpos u 5 (by decide)
  change m 6=0 at e6
  change m 7=0 at e7
  change m 8=0 at e8
  rw [e6,e7,e8,Int.mul_zero,Int.mul_zero,Int.mul_zero,Int.neg_mul] at eq
  have := Int.mul_pos hz (show 0<m 9 from e9)
  have := Int.mul_neg_of_pos_of_neg hA fa
  have := Int.mul_nonneg (Int.le_of_lt hB) fb
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hC) fc
  apply Int.lt_of_not_ge
  intro hd
  have := Int.mul_nonneg (Int.le_of_lt hD) hd
  omega

theorem three_changes (f : Int → Int) (shape : Shape f)
    (a b c d : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (fa : f a<0) (fb : 0≤f b) (fc : f c<0) : f d<0 := by
  exact weak_changes f shape a b c d ha hab hbc hcd fa fb (Int.le_of_lt fc)

#print axioms three_changes
end Paired.Band.Critical.Ray
