import UniformLinear
namespace Paired.Band.Theta.Many

theorem one_tail (ns : List Nat) (p : Nat → Bool) (h : p=occupied ∨ p=noSingle) :
    layer (ns++[1]) p=layer ns p := by
  funext k
  unfold layer rowsOf
  rw [split_box]
  apply congrArg (box ns)
  funext xs
  rw [box,bin_succ]
  rcases h with rfl|rfl <;>
    simp [box,bin,Paired.total,choose,term,occupied,noSingle,excess]

theorem constant_tail (ns : List Nat) (t : Nat) (p : Nat → Bool)
    (h : p=occupied ∨ p=noSingle) :
    layer (ns++List.replicate t 1) p=layer ns p := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ',← List.append_assoc,one_tail _ _ h,ih]

theorem direct_count (ns : List Nat) (j : Nat) (p : ∀ n ∈ ns, 0<n) :
    (flats (ns++[1]) (j+1)).length=Prow ns (j+1)+Arow ns j := by
  rw [graphic_box,split_box]
  · simp only [unit_split,box_add]; rfl
  · intro x h; simp at h; grind

theorem pad (ns : List Nat) (t j : Nat) (p : ∀ n ∈ ns, 0<n) :
    (flats (ns++List.replicate (t+1) 1) j).length=(flats (ns++[1]) j).length := by
  by_cases hj : j=0
  · subst j
    have u : ∀ x ∈ ns++List.replicate (t+1) 1, 0<x := by intro x h; simp at h; grind
    have v : ∀ x ∈ ns++[1], 0<x := by intro x h; simp at h; grind
    rw [two_layers _ _ u (by simp; omega),two_layers _ _ v (by simp)]
    unfold Prow
    rw [constant_tail _ _ _ (Or.inr rfl),one_tail _ _ (Or.inr rfl),shift,shift]
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
  rw [List.replicate_succ',← List.append_assoc,direct_count _ _ _,direct_count _ _ p]
  · unfold Prow Arow
    rw [constant_tail _ _ _ (Or.inr rfl),constant_tail _ _ _ (Or.inl rfl)]
  · intro x h; simp at h; grind

theorem accum_scale (f : Series) (m k : Nat) :
    m*accum f k=accum (fun i => m*f i) k := by
  induction k with
  | zero => simp [accum]
  | succ k ih => rw [accum,Nat.mul_add,ih]; rfl

/-- Below degree r every monomial in P has at least one empty class. -/
theorem empty_gain (ns : List Nat) (m k : Nat) (hm : 0<m)
    (big : ∀ n ∈ ns, m≤n) (hk : k<ns.length) : m*Prow ns k≤Arow ns k := by
  induction ns generalizing k with
  | nil => simp at hk
  | cons n ns ih =>
    rw [List.forall_mem_cons] at big
    have pos : ∀ x ∈ ns, 0<x := fun x h => Nat.lt_of_lt_of_le hm (big.2 x h)
    have pn : 0<n := by omega
    unfold Prow Arow
    rw [layer_step,layer_step,← dot_eq _ _ k (k+1) (by omega),
      ← dot_eq _ _ k (k+1) (by omega),accum_scale]
    apply sums_le
    intro i
    unfold row
    split
    next e =>
      cases i with
      | zero =>
        rw [free_factor,if_pos rfl,positive_factor,choose_one_eq,Nat.one_mul]
        exact Nat.mul_le_mul big.1 ((products ns pos).2.2.2 _)
      | succ i =>
        rw [local_eq _ _ (by omega),Nat.mul_left_comm]
        apply Nat.mul_le_mul_left
        apply ih _ big.2
        simp at hk; omega
    next => simp

theorem short_comparison (ns : List Nat) (m k : Nat) (hm : 0<m)
    (big : ∀ n ∈ ns, m≤n) (hk : k+1<ns.length) (small : ns.sum≤(2*ns.length-1)*m) :
    Prow ns (k+1)≤(2*ns.length-1)*Arow ns k := by
  apply Nat.le_of_mul_le_mul_left _ hm
  have a := empty_gain ns m (k+1) hm big hk
  have b := (slopes ns k).1
  have c := Nat.le_mul_of_pos_left (Arow ns (k+1)) (show 0<k+1 by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm m (2*ns.length-1)]
  exact Nat.le_trans a (Nat.le_trans c (Nat.le_trans b
    (Nat.mul_le_mul_right _ (by omega))))

#print axioms pad
#print axioms empty_gain
end Paired.Band.Theta.Many
