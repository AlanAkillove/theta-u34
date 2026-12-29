import ManyPaths
namespace Paired.Band.Theta.Many

theorem bin_mono (n : Nat) {f g : Nat → Nat} (h : ∀ x, f x≤g x) :
    bin n f≤bin n g := by
  induction n generalizing f g with
  | zero => simpa [bin,Paired.total,choose] using h 0
  | succ n ih =>
    rw [bin_succ,bin_succ]
    exact Nat.add_le_add (ih h) (ih (fun x => h (x+1)))

theorem box_mono (ns : List Nat) {f g : List Nat → Nat}
    (h : ∀ xs : List Nat, xs.length=ns.length → f xs≤g xs) : box ns f≤box ns g := by
  induction ns generalizing f g with
  | nil => exact h [] rfl
  | cons n ns ih =>
    rw [box,box]
    exact bin_mono n fun x => ih fun xs e => h (x::xs) (by simp [e])

theorem split_box (ns ms : List Nat) (f : List Nat → Nat) :
    box (ns++ms) f=box ns (fun xs => box ms (fun ys => f (xs++ys))) := by
  induction ns generalizing f with
  | nil => rfl
  | cons n ns ih =>
    rw [List.cons_append,box,box]
    apply congrArg (bin _)
    funext x
    exact ih (fun l => f (x::l))

theorem merge (n m : Nat) (f : Nat → Nat) :
    bin n (fun x => bin m (fun y => f (x+y)))=bin (n+m) f := by
  induction n generalizing f with
  | zero => simp [bin,Paired.total,choose]
  | succ n ih =>
    rw [bin_succ,Nat.succ_add,bin_succ,ih]
    simp only [Nat.succ_add,ih (fun x => f (x+1))]

theorem collapse (ns : List Nat) (f : Nat → Nat) :
    box ns (fun xs => f xs.sum)=bin ns.sum f := by
  induction ns generalizing f with
  | nil => simp [box,bin,Paired.total,choose]
  | cons n ns ih =>
    rw [box,List.sum_cons,← merge]
    apply congrArg (bin _)
    funext x
    exact ih (fun y => f (x+y))

theorem constant_box (ns : List Nat) (b : Nat) :
    box ns (fun _ => b)=2^ns.sum*b := by
  rw [collapse ns (fun _ => b)]
  induction ns.sum with
  | zero => simp [bin,Paired.total,choose]
  | succ n ih =>
    rw [bin_succ,ih,Nat.pow_succ]
    grind

def budget (k : Nat) (x : Nat) := if x≤k then 1 else 0

/-- Pascal recursion bounds every subset of at most k labels by a padded word. -/
theorem budget_bound (n k : Nat) : bin n (budget k)≤(n+1)^k := by
  induction n generalizing k with
  | zero => simp [bin,Paired.total,choose,budget]
  | succ n ih =>
    rw [bin_succ]
    cases k with
    | zero =>
      rw [show (fun x => budget 0 (x+1))=(fun _ => 0) by funext x; simp [budget],bin_empty]
      simpa using ih 0
    | succ k =>
      rw [show (fun x => budget (k+1) (x+1))=budget k by funext x; simp [budget]]
      apply Nat.le_trans (Nat.add_le_add (ih _) (ih _))
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem basic (xs : List Nat) :
    support xs≤xs.length ∧ support xs≤xs.sum ∧
    (1 ∉ xs → 2*support xs≤xs.sum) := by
  induction xs with
  | nil => simp [support]
  | cons a xs ih =>
    by_cases s : 1 ∈ xs <;> by_cases t : a=1 <;> by_cases e : a=0 <;>
      simp [support,e,s,t] at ih ⊢ <;> omega

/-- At corank j a proper support uses at most 2j labels, while a full
support needs at least one label in each of the fixed paths. -/
theorem spending (xs ys : List Nat) (j : Nat) (h : mark j (xs++ys)≠0) :
    xs.sum≤max (2*j) (xs.length+j-1) := by
  have a := basic xs
  have b := basic ys
  unfold mark rk at h
  split at h
  next u =>
    simp only [List.length_append,List.sum_append] at u
    have eq : support (xs++ys)=support xs+support ys := by simp [support]
    rw [eq] at u
    rcases u with ⟨u|u,v⟩
    · omega
    · simp only [List.mem_append,not_or] at u
      have := a.2.2 u.1
      omega
  next => contradiction

theorem upper (ns ms : List Nat) (j K : Nat) (hk : max (2*j) (ns.length+j-1)≤K) :
    box (ns++ms) (mark j) ≤ (ns.sum+1)^K*2^ms.sum := by
  rw [split_box]
  apply Nat.le_trans (m:=box ns (fun xs => budget K xs.sum*2^ms.sum))
  · apply box_mono
    intro xs hx
    rw [Nat.mul_comm,← constant_box]
    apply box_mono
    intro ys _
    by_cases h : mark j (xs++ys)=0
    · omega
    have := spending xs ys j h
    rw [budget,if_pos (by omega)]
    unfold mark; split <;> omega
  · rw [collapse ns (fun x => budget K x*2^ms.sum),bin_mul]
    exact Nat.mul_le_mul_right _ (budget_bound _ _)

#print axioms spending
#print axioms upper
end Paired.Band.Theta.Many
