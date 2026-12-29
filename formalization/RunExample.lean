import DirectPowers
namespace Paired.Band.Theta.Many

theorem pointing (n k : Nat) : choose (n+1) (k+1)*(k+1)=(n+1)*choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose_one_eq,choose]; omega
    | succ k =>
      rw [choose,Nat.add_mul]
      have e : choose (n+1) (k+1)=choose n k+choose n (k+1) := by rw [choose]
      have a := ih k
      have b := ih (k+1)
      grind

def fast : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1,k+1 => (n+1)*fast n k/(k+1)

theorem fast_eq (n k : Nat) : fast n k=choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [fast,ih,← pointing,Nat.mul_div_cancel _ (by omega)]

def calcH (m r j : Nat) :=
  power (fun i => if i=0 then 1 else fast m (i+1)) r (j+1) +
  power (fun i => fast m (i+1)) r j

theorem calc_eq (m r j : Nat) (hm : 0<m) :
    (flats (List.replicate r m ++ [1]) (j+1)).length=calcH m r j := by
  have e : localSeries noSingle m = fun i => if i=0 then 1 else fast m (i+1) := by
    funext i
    rw [free_factor,thick_factor,fast_eq]
    split <;> simp_all
  have a : localSeries occupied m = fun i => fast m (i+1) := by
    funext i; rw [positive_factor,fast_eq]
  rw [unit_formula _ _ _ hm,e,a]; rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem triple :
    let h := fun j => (flats (List.replicate 9 750 ++ [1]) j).length
    h 8^2<h 7*h 9 ∧ h 9^2<h 8*h 10 ∧ h 10^2<h 9*h 11 := by
  dsimp only
  rw [calc_eq 750 9 6 (by decide),calc_eq 750 9 7 (by decide),
    calc_eq 750 9 8 (by decide),calc_eq 750 9 9 (by decide),calc_eq 750 9 10 (by decide)]
  decide +kernel

/- The first explicit instance used here of r long paths of length 2^r
and one direct edge. The three consecutive strict inequalities include
coranks above s-2. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem dyadic_triple :
    let h := fun j => (flats (List.replicate 8 (2^8) ++ [1]) j).length
    h 7^2<h 6*h 8 ∧ h 8^2<h 7*h 9 ∧ h 9^2<h 8*h 10 := by
  dsimp only
  rw [calc_eq (2^8) 8 5 (by decide),calc_eq (2^8) 8 6 (by decide),
    calc_eq (2^8) 8 7 (by decide),calc_eq (2^8) 8 8 (by decide),calc_eq (2^8) 8 9 (by decide)]
  decide +kernel

/-- Cleared determinant of the sum of two geometric profiles. -/
theorem mixture (a b u v : Int) :
    (a*u+b*v)*(b*u+a*v)-a*b*(u+v)^2=(a-b)^2*u*v := by grind

#print axioms dyadic_triple
#print axioms mixture
#print axioms calc_eq
#print axioms triple
end Paired.Band.Theta.Many
