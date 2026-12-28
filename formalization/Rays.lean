import RayModel
namespace Paired.Band.Critical.Ray
open Theta

def Unique (P : Nat → Prop) := ∃ t, P t ∧ ∀ k, P k → k=t

/-- A signed degree-eight coefficient is harmless after division by x^8. -/
theorem crossing (f : Int → Int) (b c : Int) (hc : 0<c) (hs : Scales 8 f) :
    Unique fun t => 0<t ∧ ∀ x : Nat, 0<x →
      (f x+b*(x:Int)^8-c*(x:Int)^9<0 ↔ t≤x) := by
  let P (x : Nat) := f x+b*(x:Int)^8-c*(x:Int)^9<0
  have move (x y : Nat) (hx : 0<x) (le : x≤y) :
      (f y+b*(y:Int)^8-c*(y:Int)^9)*(x:Int)^8 ≤
        (f x+b*(x:Int)^8-c*(x:Int)^9)*(y:Int)^8 := by
    have a := hs x y (by omega) (by omega)
    have h := Int.mul_nonneg (Int.mul_nonneg (show 0≤c by omega) (show 0≤(y:Int)-x by omega))
      (Int.mul_nonneg (Int.pow_nonneg (m:=8) (Int.natCast_nonneg x))
        (Int.pow_nonneg (m:=8) (Int.natCast_nonneg y)))
    grind
  let m := (f 1+b).toNat+1
  have hm : 0<m := by unfold m; omega
  have last : P m := by
    have a := hs 1 m (by decide) (by omega)
    simp only [Int.one_pow,Int.mul_one] at a
    have h : f 1+b<c*(m:Int) := by
      have := Int.mul_le_mul_of_nonneg_right (show 1≤c by omega) (Int.natCast_nonneg m)
      unfold m at *; omega
    have := Int.mul_lt_mul_of_pos_right h (Int.pow_pos (m:=8) (show (0:Int)<m by omega))
    unfold P
    grind
  obtain ⟨t,⟨ht,h⟩,pre⟩ := first_true (fun x => 0<x ∧ P x) m ⟨hm,last⟩
  have spec (x : Nat) (hx : 0<x) : P x ↔ t≤x := by
    constructor
    · exact fun e => Nat.le_of_not_gt (fun lt => pre x lt ⟨hx,e⟩)
    · intro le
      have a := move t x ht le
      have b' := Int.mul_neg_of_neg_of_pos h (Int.pow_pos (m:=8) (show (0:Int)<x by omega))
      exact Int.neg_of_mul_neg_left (Int.lt_of_le_of_lt a b') (Int.pow_pos (by omega))
  refine ⟨t,⟨ht,spec⟩,?_⟩
  rintro k ⟨hk,H⟩
  exact Nat.le_antisymm ((H t ht).mp h) ((spec k hk).mp ((H k hk).mpr (by omega)))

theorem newton (i j k : Nat) :
    let a := i+j+k
    let b := i*j+i*k+j*k
    let c := i*j*k
    3*b≤a^2 ∧ 9*c≤a*b ∧ 3*a*c≤b^2 := by
  have sq (x y : Int) : 0≤(x-y)^2 := by
    by_cases h : y≤x
    · exact Int.pow_nonneg (by omega)
    · rw [show (x-y)^2=(y-x)^2 by grind]
      exact Int.pow_nonneg (by omega)
  have h (x y z : Int) : 3*(x*y+x*z+y*z)≤(x+y+z)^2 := by
    have := sq x y
    have := sq y z
    have := sq x z
    grind
  dsimp only
  simp only [← Int.ofNat_le,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  have := h i j k
  have := h ((i:Int)*j) ((i:Int)*k) ((j:Int)*k)
  have := Int.mul_nonneg (Int.natCast_nonneg i) (sq j k)
  have := Int.mul_nonneg (Int.natCast_nonneg j) (sq i k)
  have := Int.mul_nonneg (Int.natCast_nonneg k) (sq i j)
  grind

def Balanced (i j k : Nat) := (i*j+i*k+j*k)^2 ≤ 4*(i+j+k)*(i*j*k)

set_option maxHeartbeats 1000000 in
theorem ray_threshold (i j k d : Nat) (hi : 0<i) (hj : 0<j) (hk : 0<k)
    (hd : 0<d) (bal : Balanced i j k) :
    Unique fun t => 0<t ∧ ∀ x : Nat, 0<x →
      (gap (i*x+1) (j*x+1) (k*x+1) d<0 ↔ t≤x) := by
  cases d with
  | zero => omega
  | succ d =>
    let a := i+j+k
    let b := i*j+i*k+j*k
    let c := i*j*k
    obtain ⟨ha,hb,hc⟩ := newton i j k
    unfold Balanced at bal
    let u := a^2-3*b
    let v := a*b-9*c
    let w := b^2-3*a*c
    let l := 4*a*c-b^2
    have hs : Scales 8 (fun x => low x a b c d u v w l) := by
      unfold low
      repeat (apply horner_scale; exact Int.natCast_nonneg _)
      exact constant_scale _ _ (Int.natCast_nonneg _)
    have pos : 0<lead c d := by
      have h : 0<c := Nat.mul_pos (Nat.mul_pos hi hj) hk
      exact Int.mul_pos (Int.mul_pos (by decide) (Int.pow_pos (by omega))) (by omega)
    have e (x : Nat) : gap (i*x+1) (j*x+1) (k*x+1) (d+1)<0 ↔
        poly x a b c d u v w l < 0 := by
      have g := ray_eq i j k d x
      have f := expansion a b c d u v w l x (Nat.sub_add_cancel ha) (Nat.sub_add_cancel hb)
        (Nat.sub_add_cancel hc) (Nat.sub_add_cancel bal)
      rw [← show a=i+j+k from rfl,← show b=i*j+i*k+j*k from rfl,← show c=i*j*k from rfl,f] at g
      omega
    simp only [e]
    exact crossing (fun x => low x a b c d u v w l) (topCoeff a b c d) (lead c d) pos hs

#print axioms ray_threshold
def fails (a b c d j : Nat) :=
  whitney a b c d j ^ 2 < whitney a b c d (j-1)*whitney a b c d (j+1)

theorem at_two (a b c d : Nat) : fails a b c d 2 ↔ gap a b c d<0 := by
  rw [fails,gap,← Int.natCast_pow,← Int.natCast_mul]
  simp only [Nat.reduceSub,Nat.reduceAdd]
  exact Int.ofNat_lt.symm.trans (by omega)

theorem graphic_ray (i j k d : Nat) (hi : 0<i) (hj : 0<j) (hk : 0<k)
    (hd : 0<d) (bal : Balanced i j k) :
    Unique fun t => 0<t ∧ ∀ x m : Nat, 0<x → 0<m →
      (fails (i*x+1) (j*x+1) (k*x+1) d m ↔ m=2 ∧ t≤x) := by
  obtain ⟨t,⟨ht,h⟩,uniq⟩ := ray_threshold i j k d hi hj hk hd bal
  refine ⟨t,⟨ht,?_⟩,?_⟩
  · intro x m hx hm
    by_cases e : m=2
    · subst m
      rw [at_two,h x hx]
      simp
    have := graphic_log_concave (i*x+1) (j*x+1) (k*x+1) d m
      (by omega) (by omega) (by omega) hd hm e
    unfold fails
    omega
  · rintro r ⟨hr,H⟩
    apply uniq r
    refine ⟨hr,?_⟩
    intro x hx
    simpa only [at_two,true_and] using H x 2 hx (by decide)

#print axioms graphic_ray
end Paired.Band.Critical.Ray
