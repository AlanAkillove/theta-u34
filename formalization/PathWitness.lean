import PathBudget
namespace Paired.Band.Theta.Many

theorem one_term (n k : Nat) (f : Nat → Nat) : choose n k*f k≤bin n f := by
  rw [← bin_point,← bin_mul]
  apply bin_mono
  intro x
  split <;> simp_all

theorem two_bound (n m k : Nat) (hn : 2≤n) (hm : n≤m) (hk : k=1 ∨ k=2) :
    n^k ≤ 4*choose m k := by
  rcases hk with rfl|rfl
  · rw [choose_one_eq,Nat.pow_one]; omega
  · apply Nat.le_trans (Nat.pow_le_pow_left hm 2)
    have h := (falling m).1
    have p := Int.mul_nonneg (show 0≤(m:Int) by omega) (show 0≤(m:Int)-2 by omega)
    rw [← Int.ofNat_le]
    simp
    grind

theorem pick_scaled (t : Nat) (ns xs : List Nat) (f : List Nat → Nat) (n : Nat)
    (hn : 2≤n) (big : ∀ m ∈ ns, n≤m) (hx : xs.length=ns.length)
    (small : ∀ x ∈ xs, x=1 ∨ x=2) (h : t≤f xs) :
    n^xs.sum*t≤4^ns.length*box ns f := by
  induction ns generalizing xs f with
  | nil =>
    have : xs=[] := by simpa using hx
    subst xs; simpa [box] using h
  | cons m ms ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      simp only [List.forall_mem_cons] at big small
      have t := ih xs (fun l => f (x::l)) big.2 (by simpa using hx) small.2 h
      have u := one_term m x (fun y => box ms (fun l => f (y::l)))
      rw [List.sum_cons,Nat.pow_add,Nat.mul_assoc,box,List.length_cons,Nat.pow_succ]
      apply Nat.le_trans (Nat.mul_le_mul (two_bound n m x hn big.1 small.1) t)
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ u)
      exact Nat.le_of_eq (by grind)

theorem prefix_pick (ns xs : List Nat) (f : List Nat → Nat) (n : Nat)
    (hn : 2≤n) (big : ∀ m ∈ ns, n≤m) (hx : xs.length=ns.length)
    (small : ∀ x ∈ xs, x=1 ∨ x=2) (h : 1≤f xs) :
    n^xs.sum≤4^ns.length*box ns f := by
  simpa using pick_scaled 1 ns xs f n hn big hx small h

theorem suffix_pick (ms : List Nat) (b : Nat) (hb : b≤1) (pos : ∀ m ∈ ms, 0<m)
    (f : List Nat → Nat) (h : 1≤f (List.replicate ms.length b)) : 1≤box ms f := by
  induction ms generalizing f with
  | nil => exact h
  | cons m ms ih =>
    rw [List.length_cons,List.replicate_succ] at h
    simp only [List.forall_mem_cons] at pos
    have c : 1≤choose m b := by
      cases b with
      | zero => simp [choose]
      | succ k =>
        have : k=0 := by omega
        subst k; rw [choose_one_eq]; exact pos.1
    rw [box]
    apply Nat.le_trans _ (one_term m b _)
    exact Nat.mul_pos c (ih pos.2 (fun ys => f (b::ys)) h)

theorem rep (n : Nat) :
    (List.replicate n 2).sum=2*n ∧ support (List.replicate n 2)=n ∧
    (List.replicate n 1).sum=n ∧ support (List.replicate n 1)=n ∧
    (List.replicate n 0).sum=0 ∧ support (List.replicate n 0)=0 := by
  induction n with
  | zero => simp [support]
  | succ n ih =>
    simp only [List.replicate_succ,List.sum_cons,support,List.filter_cons] at ih ⊢
    simp; omega

/-- Pair all but three growing classes, and use one label in every other class. -/
theorem below (ns ms : List Nat) (n r : Nat) (hr : ns.length=r+3)
    (hn : 2≤n) (big : ∀ m ∈ ns, n≤m) (pos : ∀ m ∈ ms, 0<m) :
    n^(2*r+3)≤4^ns.length*box (ns++ms) (mark (r+1)) := by
  let xs := List.replicate r 2 ++ [1,1,1]
  have e : xs.sum=2*r+3 := by simp [xs,(rep r).1]
  rw [split_box,← e]
  apply prefix_pick ns xs _ n hn big (by simp [xs,hr]) (by
    intro a ha; simp [xs] at ha; grind)
  apply suffix_pick ms 1 (by decide) pos
  have u := rep r
  have v := rep ms.length
  have eq : support (xs++List.replicate ms.length 1)=r+3+ms.length := by
    simp [support,xs] at u v ⊢; omega
  simp only [mark,rk,eq,List.length_append,List.sum_append,e,List.length_replicate]
  rw [show xs.length=r+3 by simp [xs],v.2.2.1]
  split <;> omega

/-- Leave all fixed classes empty and take one pair in every growing class. -/
theorem above (ns ms : List Nat) (n : Nat) (nonempty : 0<ms.length)
    (hn : 2≤n) (big : ∀ m ∈ ns, n≤m) (pos : ∀ m ∈ ms, 0<m) :
    n^(2*ns.length)≤4^ns.length*box (ns++ms) (mark ns.length) := by
  rw [split_box,← (rep ns.length).1]
  apply prefix_pick ns (List.replicate ns.length 2) _ n hn big (by simp) (by
    intro a ha; simp at ha; omega)
  apply suffix_pick ms 0 (by decide) pos
  have u := rep ns.length
  have v := rep ms.length
  have eq : support (List.replicate ns.length 2++List.replicate ms.length 0)=ns.length := by
    simp [support] at u v ⊢
  simp only [mark,rk,eq,List.sum_append,List.length_append,List.length_replicate,u.1,v.2.2.2.2.1]
  rw [if_pos] <;> simp <;> omega

#print axioms below
#print axioms above
end Paired.Band.Theta.Many
