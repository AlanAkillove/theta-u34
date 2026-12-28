import Threshold
namespace Paired.Band
namespace Critical

/-- Integer bisection maintains a nonpositive left endpoint and a
positive right endpoint. The interval width strictly decreases. -/
def bisect (d lo hi : Nat) : Nat :=
  if hi≤lo+1 then lo
  else
    let m := (lo+hi)/2
    if cubic m d≤0 then bisect d m hi else bisect d lo m
termination_by hi-lo
decreasing_by all_goals omega

theorem bisect_spec (d lo hi : Nat) (le : lo<hi)
    (left : cubic lo d≤0) (right : 0<cubic hi d) : brackets d (bisect d lo hi) := by
  rw [bisect]
  split
  next h =>
    have e : hi=lo+1 := by omega
    subst hi
    exact ⟨left,by simpa only [Int.natCast_succ] using right⟩
  next h =>
    dsimp only
    split
    next hm => exact bisect_spec _ _ _ (by omega) hm right
    next hm => exact bisect_spec _ _ _ (by omega) left (Int.lt_of_not_ge hm)
termination_by hi-lo
decreasing_by all_goals omega

def computeThreshold (d : Nat) := locate d (bisect d (8*d) (9*d))

theorem compute_correct (d : Nat) (hd : 0<d) :
    computeThreshold d = threshold d := by
  apply locate_eq _ _ hd
  apply bisect_spec _ _ _ (by omega)
  · apply Int.le_of_not_gt
    intro h
    have := beyond _ _ (by omega) (show (0:Int)<d by omega) h
    omega
  · apply Int.lt_of_not_ge
    intro h
    have := cubic_limit _ _ (show (0:Int)<d by omega) h
    omega

theorem executable_failure (n d j : Nat) (hn : 0<n) (hd : 0<d) (hj : 0<j) :
    Theta.whitney n n n d j ^ 2 <
      Theta.whitney n n n d (j-1)*Theta.whitney n n n d (j+1) ↔
    j=2 ∧ computeThreshold d≤n := by
  rw [compute_correct d hd]
  exact family_failure n d j hn hd hj

#print axioms compute_correct
#print axioms executable_failure
end Critical
end Paired.Band
