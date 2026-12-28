import CubicFloor
namespace Paired.Band
namespace Critical
open Theta

theorem score_gap (n d : Nat) (hn : 0<n) (hd : 0<d) :
    144*gap n n n d = score ((n:Int)-1) (d-1) := by
  cases n with
  | zero => omega
  | succ x =>
    cases d with
    | zero => omega
    | succ y => simpa using score_eq x y

theorem stays_negative (d n m : Nat) (hd : 0<d) (hn : 0<n) (le : n≤m)
    (h : gap n n n d<0) : gap m m m d<0 := by
  have e := score_gap n d hn hd
  have f := score_gap m d (by omega) hd
  have := persists ((n:Int)-1) ((m:Int)-1) (d-1) (by omega) (by omega) (by omega)
  omega

theorem endpoints (d : Nat) (hd : 0<d) :
    let k := rootFloor d
    0≤gap (k+15) (k+15) (k+15) d ∧ gap (k+18) (k+18) (k+18) d<0 := by
  let k := rootFloor d
  have r : 8*d≤k := (floor_range d hd).1
  obtain ⟨l,u⟩ := floor_spec d hd
  have e : ((↑(d-1:Nat)):Int)+1 = (d:Int) := by omega
  have a := safe_shift k (d-1) (by omega) (by rw [e]; exact l)
  have b := sufficient ((k:Int)+1) (d-1) (by omega) (by rw [e]; exact u)
  have p := score_gap (k+15) d (by omega) hd
  have q := score_gap (k+18) d (by omega) hd
  rw [show (↑(k+15:Nat):Int)-1=(k:Int)+14 by omega] at p
  rw [show (↑(k+18:Nat):Int)-1=(k:Int)+1+16 by omega] at q
  change 0≤gap (k+15) (k+15) (k+15) d ∧ gap (k+18) (k+18) (k+18) d<0
  omega

def ThresholdAt (d k : Nat) := 0<k ∧ ∀ n : Nat, 0<n → (gap n n n d<0 ↔ k≤n)

theorem threshold_exists (d : Nat) (hd : 0<d) : ∃ k, ThresholdAt d k := by
  obtain ⟨k,⟨p,h⟩,before⟩ := first_true (fun n => 0<n ∧ gap n n n d<0)
    (rootFloor d+18) ⟨by omega,(endpoints d hd).2⟩
  exact ⟨k,p,fun n hn => ⟨fun g => Nat.le_of_not_gt (fun t => before n t ⟨hn,g⟩),
    fun le => stays_negative d k n hd p le h⟩⟩

theorem threshold_unique (d k l : Nat) (a : ThresholdAt d k) (b : ThresholdAt d l) : k=l := by
  have := (a.2 l b.1).mp ((b.2 l b.1).mpr (Nat.le_refl _))
  have := (b.2 k a.1).mp ((a.2 k a.1).mpr (Nat.le_refl _))
  omega

noncomputable def threshold (d : Nat) :=
  if h : 0<d then Classical.choose (threshold_exists d h) else 0

theorem threshold_spec (d : Nat) (hd : 0<d) : ThresholdAt d (threshold d) := by
  rw [threshold,dif_pos hd]
  exact Classical.choose_spec (threshold_exists d hd)

/-- The first failing integer is one of only three consecutive candidates. -/
theorem growth (d : Nat) (hd : 0<d) :
    rootFloor d+16≤threshold d ∧ threshold d≤rootFloor d+18 := by
  have h := (threshold_spec d hd).2
  have e := endpoints d hd
  have a := h (rootFloor d+15) (by omega)
  have b := h (rootFloor d+18) (by omega)
  omega

theorem growth_step (d : Nat) (hd : 0<d) :
    threshold d+6≤threshold (d+1) ∧ threshold (d+1)≤threshold d+11 := by
  have := growth d hd
  have := growth (d+1) (by omega)
  have := floor_step d hd
  omega

theorem family_failure (n d j : Nat) (hn : 0<n) (hd : 0<d) (hj : 0<j) :
    whitney n n n d j ^ 2 < whitney n n n d (j-1)*whitney n n n d (j+1) ↔
    j=2 ∧ threshold d≤n := by
  by_cases e : j=2
  · subst j
    rw [← (threshold_spec d hd).2 n hn,gap,← Int.natCast_pow,← Int.natCast_mul]
    simp only [Nat.reduceSub,Nat.reduceAdd,true_and]
    exact Int.ofNat_lt.symm.trans (by omega)
  · have := graphic_log_concave n n n d j hn hn hn hd hj e
    omega

#print axioms threshold_unique
#print axioms threshold_spec
#print axioms growth
#print axioms growth_step
#print axioms family_failure

/-- An integer epsilon estimate. At any requested resolution 1/q the
slope T(d)/d is within 1/q of (floor(rho*q)+1)/q once d >= 18q. -/
theorem slope_limit (q d : Nat) (hq : 0<q) (large : 18*q≤d) :
    rootFloor q*d < threshold d*q ∧ threshold d*q < (rootFloor q+2)*d := by
  have hd : 0<d := by omega
  have a := floor_compare q d hq hd
  have b := floor_compare d q hd hq
  obtain ⟨l,h⟩ := growth d hd
  have u := Nat.mul_le_mul_right q l
  have v := Nat.mul_le_mul_right q h
  rw [Nat.add_mul] at a b u v
  rw [Nat.add_mul (rootFloor q) 2]
  omega

/-- Given any certified cubic bracket, at most two exact comparisons
of integer scores determine the threshold. -/
def locate (d k : Nat) :=
  if score ((k:Int)+15) (d-1)<0 then k+16
  else if score ((k:Int)+16) (d-1)<0 then k+17 else k+18

theorem locate_eq (d k : Nat) (hd : 0<d) (br : brackets d k) :
    locate d k = threshold d := by
  have eq : k = rootFloor d := by
    obtain ⟨a,b⟩ := br
    obtain ⟨c,e⟩ := floor_spec d hd
    by_cases h : k < rootFloor d
    · have := cubic_above ((k:Int)+1) (rootFloor d) d (by omega) (by omega) (by omega) b
      omega
    by_cases t : rootFloor d < k
    · have := cubic_above ((rootFloor d:Int)+1) k d (by omega) (by omega) (by omega) e
      omega
    omega
  have p := growth d hd
  rw [← eq] at p
  have a := (threshold_spec d hd).2 (k+16) (by omega)
  have b := (threshold_spec d hd).2 (k+17) (by omega)
  have u := score_gap (k+16) d (by omega) hd
  have v := score_gap (k+17) d (by omega) hd
  rw [show (↑(k+16:Nat):Int)-1=(k:Int)+15 by omega] at u
  rw [show (↑(k+17:Nat):Int)-1=(k:Int)+16 by omega] at v
  unfold locate
  split <;> try split
  all_goals omega

#print axioms slope_limit
#print axioms locate_eq

end Critical
end Paired.Band
