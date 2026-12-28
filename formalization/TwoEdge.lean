import SymmetricGap
namespace Paired.Band
namespace Critical
open Theta

def bend (n : Int) := 8+(n-2)*(130-4*n)
def tailSign (n : Int) := n^6*bend n+n^4*(337*n-351)+n^2*(205*n-69)+16*n-4

theorem tail_positive (n : Int) (lo : 1≤n) (hi : n≤32) : 0 < tailSign n := by
  by_cases e : n=1
  · subst n; decide
  have b := Int.mul_nonneg (show 0≤n-2 by omega) (show 0≤130-4*n by omega)
  have u := Int.mul_nonneg (Int.pow_nonneg (m:=6) (show 0≤n by omega))
    (show 0≤bend n by unfold bend; omega)
  have v := Int.mul_nonneg (Int.pow_nonneg (m:=4) (show 0≤n by omega))
    (show 0≤337*n-351 by omega)
  have w := Int.mul_nonneg (Int.pow_nonneg (m:=2) (show 0≤n by omega))
    (show 0≤205*n-69 by omega)
  unfold tailSign
  omega

theorem tail_negative (n : Int) (lo : 33≤n) : tailSign n < 0 := by
  have b : bend n ≤ -54 := by
    have := Int.mul_nonneg (show 0≤n-33 by omega) (show 0≤4*n-6 by omega)
    rw [show bend n = -54-(n-33)*(4*n-6) by unfold bend; grind]
    omega
  have m := Int.mul_le_mul_of_nonneg_left b (show 0≤n by omega)
  have u := Int.mul_nonpos_of_nonneg_of_nonpos (Int.pow_nonneg (m:=5) (show 0≤n by omega))
    (show n*bend n+337≤0 by omega)
  have v := Int.mul_nonpos_of_nonneg_of_nonpos (Int.pow_nonneg (m:=3) (show 0≤n by omega))
    (show 205-351*n≤0 by omega)
  have w := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤n by omega) (show 16-69*n≤0 by omega)
  rw [show tailSign n=n^5*(n*bend n+337)+n^3*(205-351*n)+n*(16-69*n)-4 by
    unfold tailSign; grind]
  omega

theorem two_edge_gap (n : Nat) (hn : 0<n) :
    16*gap n n n 2 = (n:Int)*tailSign n := by
  have e := quadratic n n n 2 hn hn hn (by decide)
  have h : 576*gap n n n 2 = 36*((n:Int)*tailSign n) := by
    rw [e]
    simp only [A,B,C,s,p,t,r,q,u,v,w,tailSign,bend,show ((2:Nat):Int)=2 from rfl]
    grind
  omega

theorem two_edge_failure (n j : Nat) (hn : 0<n) (hj : 0<j) :
    whitney n n n 2 j ^ 2 < whitney n n n 2 (j-1)*whitney n n n 2 (j+1) ↔
      j=2 ∧ 33≤n := by
  by_cases e : j=2
  · subst j
    have z : gap n n n 2 < 0 ↔ 33≤n := by
      have g := two_edge_gap n hn
      by_cases h : 33≤n
      · have := Int.mul_neg_of_pos_of_neg (show (0:Int)<n by omega) (tail_negative n (by omega))
        omega
      · have := Int.mul_pos (show (0:Int)<n by omega) (tail_positive n (by omega) (by omega))
        omega
    rw [← z,gap,← Int.natCast_pow,← Int.natCast_mul]
    simp only [Nat.reduceSub,Nat.reduceAdd,true_and]
    exact Int.ofNat_lt.symm.trans (by omega)
  · have := graphic_log_concave n n n 2 j hn hn hn (by decide) hj e
    omega

#print axioms two_edge_gap
#print axioms two_edge_failure
end Critical
end Paired.Band
