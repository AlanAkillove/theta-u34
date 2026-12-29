import PathBudget
namespace Paired.Band.Theta.Many

/-- Include a singleton in every empty class, all at once. -/
def fill (xs : List Nat) := xs.map (fun x => max x 1)

theorem fill_stats (xs : List Nat) :
    (fill xs).length=xs.length ∧ support (fill xs)=xs.length ∧
    (fill xs).sum+support xs=xs.sum+xs.length := by
  induction xs with
  | nil => simp [fill,support]
  | cons x xs ih =>
    cases x <;> simp [fill,support] at ih ⊢ <;> omega

theorem fill_step (xs : List Nat) (h : support xs<xs.length) :
    admissible (fill xs) ∧ (fill xs).sum-rk (fill xs)=xs.sum-rk xs+1 := by
  have := fill_stats xs
  have := basic xs
  unfold admissible rk
  omega

/-- Number of labels removable while keeping the set cyclic, using a
threshold of two on full support or three on proper support. -/
def removable (k : Nat) (xs : List Nat) :=
  (xs.map (fun x => if k≤x then x else 0)).sum

theorem retained (xs : List Nat) (k : Nat) :
    xs.sum≤removable (k+1) xs+k*support xs := by
  induction xs with
  | nil => simp [removable,support]
  | cons x xs ih =>
    by_cases h : x=0
    · simpa [h,removable,support] using ih
    simp [removable,support,h,Nat.mul_succ] at ih ⊢
    split <;> omega

theorem removal_bound (xs : List Nat) (j : Nat) (hj : xs.sum-rk xs=j+1)
    (s : Nat) (hs : xs.length=s) (two : 2≤s) :
    j+2≤s+removable (if support xs=s then 2 else 3) xs := by
  have a := retained xs 1
  have b := retained xs 2
  have := basic xs
  simp only [Nat.reduceAdd] at a b
  unfold rk at hj
  split <;> omega

/-- Compare a log-concave sequence of weights with a constant floor.
A strict upward bend must straddle the floor. -/
theorem bend (x y z c : Nat) (xy : x≤y) (yz : y≤z) (lc : x*z≤y^2)
    (h : (max c y)^2<max c x*max c z) : x<c ∧ c<z := by
  constructor
  · apply Nat.lt_of_not_ge
    intro a
    rw [Nat.max_eq_right a,Nat.max_eq_right (show c≤y by omega),
        Nat.max_eq_right (show c≤z by omega)] at h
    omega
  · apply Nat.lt_of_not_ge
    intro a
    rw [Nat.max_eq_left a,Nat.max_eq_left (show y≤c by omega),
        Nat.max_eq_left (show x≤c by omega),Nat.pow_two] at h
    omega

theorem adjacent_bends (w : Nat → Nat) (c : Nat)
    (inc : ∀ i j, i≤j → w i≤w j)
    (lc : ∀ j, 1≤j → w (j-1)*w (j+1)≤w j^2)
    (i j : Nat) (hi : 1≤i) (le : i≤j)
    (a : (max c (w i))^2<max c (w (i-1))*max c (w (i+1)))
    (b : (max c (w j))^2<max c (w (j-1))*max c (w (j+1))) :
    j≤i+1 := by
  have l := (bend _ _ _ c (inc _ _ (by omega)) (inc _ _ (by omega)) (lc i hi) a).2
  have u := (bend _ _ _ c (inc _ _ (by omega)) (inc _ _ (by omega)) (lc j (by omega)) b).1
  apply Nat.le_of_not_gt
  intro e
  have := inc (i+1) (j-1) (by omega)
  omega

#print axioms fill_step
#print axioms removal_bound
#print axioms adjacent_bends
end Paired.Band.Theta.Many
