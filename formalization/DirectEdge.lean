import Graphic
namespace Paired.Band
open Theta

def pairs (a b c : Nat) := a*b + a*c + b*c
def cross (a b c x y z : Nat) := a*(y+z)+b*(x+z)+c*(x+y)
def markedSum (a b c x y z : Nat) := a*y*z+b*x*z+c*x*y

def firstCount (a b c : Nat) := choose a 2+choose b 2+choose c 2+a*b*c

def secondCount (a b c : Nat) :=
  let x := choose a 2
  let y := choose b 2
  let z := choose c 2
  choose a 3+choose b 3+choose c 3+pairs x y z+markedSum x y z a b c

def thirdCount (a b c : Nat) :=
  let x := choose a 2
  let y := choose b 2
  let z := choose c 2
  let u := choose a 3
  let v := choose b 3
  let w := choose c 3
  choose a 4+choose b 4+choose c 4+cross x y z u v w+x*y*z+
    markedSum u v w a b c+markedSum a b c x y z

theorem choose_one_eq (a : Nat) : choose a 1=a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [choose,ih,choose,Nat.add_comm]

theorem low_orders (a b c : Nat) :
    hNat (a,b,c,1) 1=firstCount a b c ∧
    hNat (a,b,c,1) 2=secondCount a b c ∧
    hNat (a,b,c,1) 3=thirdCount a b c := by
  have e (k : Nat) : choose 1 (k+2)=0 := choose_zero _ _ (by omega)
  simp [hNat_eq_hCoeff,hCoeff,conv4,conv2,convSum,PcoeffM,QcoeffM,FcoeffM,
    fCoeffM,choose_one_eq,show choose 1 2=0 from e 0,show choose 1 3=0 from e 1,
    show choose 1 4=0 from e 2,firstCount,secondCount,thirdCount,pairs,cross,markedSum]
  grind

theorem direct_edge (a b c j : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hj : 0<j) (hne : j≠2) :
    whitney a b c 1 (j-1) * whitney a b c 1 (j+1) ≤ whitney a b c 1 j ^ 2 := by
  cases j with
  | zero => contradiction
  | succ k =>
    have g := short_class_gap a b c 1 k hne (by simp [large])
    simp only [graphic_identity a b c 1 _ ha hb hc (by decide),hNat_eq_hCoeff,
      Nat.add_sub_cancel,Nat.pow_two]
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.natCast_mul]
    exact Int.le_of_sub_nonneg g

#print axioms low_orders
#print axioms direct_edge

def deltaTwo (a b c : Nat) : Int :=
  (secondCount a b c : Int)^2 - (firstCount a b c : Int)*thirdCount a b c

theorem graphic_two (a b c : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (whitney a b c 1 2 : Int)^2 - (whitney a b c 1 1 : Int)*whitney a b c 1 3 =
      deltaTwo a b c := by
  obtain ⟨u,v,w⟩ := low_orders a b c
  simp only [graphic_identity a b c 1 _ ha hb hc (by decide),u,v,w,deltaTwo]

theorem falling (n : Nat) :
    2*(choose n 2 : Int)=(n:Int)*(n-1) ∧
    6*(choose n 3 : Int)=(n:Int)*(n-1)*(n-2) ∧
    24*(choose n 4 : Int)=(n:Int)*(n-1)*(n-2)*(n-3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [choose,choose,choose,choose_one_eq]
    simp only [Int.natCast_add,Int.natCast_one]
    grind

def turn (n : Int) := 8+(n-2)*(25-n)
def signFactor (n : Int) := 2*n^4*turn n + 49*n^3-14*n^2-n+2

theorem diagonal_gap (n : Nat) :
    16 * deltaTwo n n n = (n:Int)^2*(n-1)*signFactor n := by
  obtain ⟨a,b,c⟩ := falling n
  simp only [deltaTwo,firstCount,secondCount,thirdCount,pairs,cross,markedSum,signFactor,turn,
    Int.natCast_mul,Int.natCast_add]
  grind

#print axioms graphic_two
#print axioms diagonal_gap

theorem before_turn (x : Int) (lo : 2≤x) (hi : x≤25) : 0 < signFactor x := by
  have a := Int.mul_nonneg (show 0≤x-2 by omega) (show 0≤25-x by omega)
  have b := Int.mul_nonneg (show 0≤x by omega) (show 0≤x-1 by omega)
  have c := Int.mul_nonneg (Int.pow_nonneg (m:=2) (show 0≤x by omega)) (show 0≤49*x-15 by omega)
  have d := Int.mul_nonneg (Int.pow_nonneg (m:=4) (show 0≤x by omega)) (show 0≤turn x by unfold turn; omega)
  rw [show signFactor x = 2*(x^4*turn x)+x^2*(49*x-15)+x*(x-1)+2 by unfold signFactor; grind]
  omega

theorem after_turn (x : Int) (lo : 26≤x) : signFactor x < 0 := by
  have a := Int.mul_nonneg (show 0≤x-26 by omega) (show 0≤x-1 by omega)
  have t : turn x ≤ -16 := by
    rw [show turn x = -16-(x-26)*(x-1) by unfold turn; grind]
    omega
  have b := Int.mul_le_mul_of_nonneg_left t (show 0≤x by omega)
  have c := Int.mul_nonpos_of_nonneg_of_nonpos (Int.pow_nonneg (m:=3) (show 0≤x by omega))
    (show 2*(x*turn x)+49≤0 by omega)
  have d := Int.pow_nonneg (m:=2) (show 0≤x by omega)
  rw [show signFactor x=x^3*(2*(x*turn x)+49)-14*x^2-x+2 by unfold signFactor; grind]
  omega

theorem diagonal_negative (n : Nat) (hn : 0<n) :
    deltaTwo n n n < 0 ↔ 26≤n := by
  have g := diagonal_gap n
  by_cases h : 26≤n
  · have p := Int.mul_pos (Int.pow_pos (m:=2) (show (0:Int)<n by omega)) (show (0:Int)<n-1 by omega)
    have := Int.mul_neg_of_pos_of_neg p (after_turn n (by omega))
    omega
  · by_cases e : n=1
    · subst n; simp at g; omega
    have p := Int.mul_nonneg (Int.pow_nonneg (m:=2) (show (0:Int)≤n by omega)) (show (0:Int)≤n-1 by omega)
    have := Int.mul_nonneg p (Int.le_of_lt (before_turn n (by omega) (by omega)))
    omega

theorem unique_failure (n j : Nat) (hn : 0<n) (hj : 0<j) :
    whitney n n n 1 j ^ 2 < whitney n n n 1 (j-1)*whitney n n n 1 (j+1) ↔
      j=2 ∧ 26≤n := by
  by_cases e : j=2
  · subst j
    have h := graphic_two n n n hn hn hn
    rw [← diagonal_negative n hn,← h,← Int.natCast_pow,← Int.natCast_mul]
    simp only [Nat.reduceSub,Nat.reduceAdd,true_and]
    exact (Int.ofNat_lt.symm.trans (by omega))
  · have := direct_edge n n n j hn hn hn hj e
    omega

#print axioms unique_failure
end Paired.Band
