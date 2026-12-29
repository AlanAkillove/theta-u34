import MovingPaths
namespace Paired.Band.Theta.Many

/-- A distinguished path can pay for one excess label. -/
theorem charge (n : Nat) (f g : Nat → Nat) (zero : f 0≤g 0)
    (next : ∀ x, f (x+1)≤g x) : bin n f≤(n+1)*bin n g := by
  induction n with
  | zero => simpa [bin,Paired.total,choose] using zero
  | succ n ih =>
    rw [bin_succ,bin_succ n g,Nat.succ_mul]
    have := bin_mono n next
    have := Nat.mul_le_mul_left (n+1)
      (Nat.le_add_right (bin n g) (bin n (fun x => g (x+1))))
    omega

theorem marked_upper (ns ms : List Nat) (n : Nat) :
    let j := ns.length-1
    box (ns++n::ms) (mark j) ≤ ((ns.sum+n)+1)^(2*j)*((n+1)*2^ms.sum) := by
  let j := ns.length-1
  let K := 2*j
  let S := 2^ms.sum
  let g := fun xs : List Nat => budget K xs.sum*((n+1)*S)
  apply Nat.le_trans (m:=box (ns++[n]) g)
  · rw [split_box,split_box ns [n]]
    apply box_mono
    intro xs hx
    let f := fun y => box ms (fun ys => mark j (xs++y::ys))
    let h := fun y => budget K (xs.sum+y)*S
    have a (y z : Nat) (hz : y=z+1 ∨ (y=0 ∧ z=0)) : f y≤h z := by
      unfold f h S
      rw [Nat.mul_comm,← constant_box]
      apply box_mono
      intro ys _
      by_cases e : mark j (xs++y::ys)=0
      · omega
      have b := spending xs (y::ys) j e
      have c := spending (xs++[y]) ys j (by simpa using e)
      simp only [List.sum_append,List.length_append,List.sum_cons,List.sum_nil,
        List.length_cons,List.length_nil,Nat.add_zero] at c
      have bound : xs.sum+z≤K := by unfold K j at *; omega
      rw [budget,if_pos bound]
      unfold mark; split <;> omega
    change bin n f ≤ bin n (fun y => g (xs++[y]))
    apply Nat.le_trans (charge n f h (a 0 0 (.inr ⟨rfl,rfl⟩)) (fun x => a _ x (.inl rfl)))
    rw [show (n+1)*bin n h=bin n (fun y => h y*(n+1)) by rw [bin_mul n h (n+1),Nat.mul_comm]]
    apply bin_mono
    intro y
    simp [g,h,Nat.mul_assoc,Nat.mul_comm]
  · unfold g
    rw [collapse (ns++[n]) (fun x => budget K x*((n+1)*S)),bin_mul]
    simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (budget_bound _ _)

theorem marked_lower (ns ms : List Nat) (x n r : Nat) (hr : ns.length=r+3)
    (hx : 2≤x) (big : ∀ m ∈ ns, x≤m) (pos : ∀ m ∈ ms, 0<m) :
    x^(2*r+3)*n≤4^ns.length*box (ns++n::ms) (mark (r+1)) := by
  let xs := List.replicate r 2 ++ [1,1,1]
  have e : xs.sum=2*r+3 := by simp [xs,(rep r).1]
  rw [split_box,← e]
  apply pick_scaled n ns xs _ x hx big (by simp [xs,hr]) (by
    intro a ha; simp [xs] at ha; grind)
  rw [box]
  apply Nat.le_trans _ (one_term n 1 _)
  rw [choose_one_eq]
  apply Nat.le_mul_of_pos_right
  apply suffix_pick ms 1 (by decide) pos
  have u := rep r
  have v := rep ms.length
  have eq : support (xs++1::List.replicate ms.length 1)=r+4+ms.length := by
    simp [support,xs] at u v ⊢; omega
  simp only [mark,rk,eq,List.length_append,List.length_cons,List.sum_append,List.sum_cons,
    e,List.length_replicate]
  rw [show xs.length=r+3 by simp [xs],v.2.2.1]
  split <;> omega

#print axioms marked_upper
#print axioms marked_lower
end Paired.Band.Theta.Many
