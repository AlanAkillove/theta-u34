import UnionPairs

namespace Paired

def support (xs : List Nat) := (xs.filter (· != 0)).length
def rank (xs : List Nat) := min (support xs) 3

/-- Splitting the occupancy list picks a class with at least one label.
    Deleting any one of those labels must leave the rank unchanged. -/
def cyclic (xs : List Nat) : Prop :=
  ∀ (l r : List Nat) (n : Nat), xs = l ++ (n+1) :: r →
    rank (l ++ n :: r) = rank xs

theorem cyclic_iff (xs : List Nat) :
    cyclic xs ↔ 4 ≤ support xs ∨ 1 ∉ xs := by
  constructor
  · intro h
    by_cases hx : 1 ∈ xs
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
      have he := h l r 0 rfl
      simp [rank, support] at he ⊢
      omega
    · exact Or.inr hx
  · intro h l r n he
    subst xs
    cases n with
    | zero =>
      simp [rank, support] at h ⊢
      omega
    | succ n => simp [rank, support]

theorem defect_spec (xs : List Nat) (d : Nat) :
    defect xs = some d ↔ cyclic xs ∧ xs.sum - rank xs = d := by
  rw [cyclic_iff]
  by_cases hx : 1 ∈ xs <;> by_cases hr : support xs < 4 <;>
    simp [defect, rank, show (xs.filter (· != 0)).length = support xs from rfl, hx, hr] <;> omega

#print axioms cyclic_iff
#print axioms defect_spec
end Paired
