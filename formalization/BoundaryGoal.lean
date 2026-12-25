import Active
import MixedBound
namespace Paired.Band

/-- Only the two-boundary phase is still charged against the interior.
Both quantities below are evaluated on the explicit grid. -/
def pairBudget (xs : List Cells) (k : Nat) (r : Profile) :=
  let l := row xs k r
  (ordinary r → 0 ≤ l.inside + 3*l.boundary) ∧
  (¬ordinary r → 0 ≤ l.inside + 2*l.boundary)

theorem paid (xs : List Cells) (k : Nat) (r : Profile)
    (h : pairBudget xs k r) : 0 ≤ (row xs k r).total := by
  have m := mixed_row xs k r
  unfold Central.Layer.total
  by_cases q : ordinary r
  · have hm := m.1 q
    have hb := h.1 q
    omega
  · have hm := m.2 q
    have hb := h.2 q
    omega

theorem off_two_of_boundary (a b c d k : Nat) (hk : k+1 ≠ 2)
    (h : ∀ i j l n, i+2 ≤ a → j+2 ≤ b → l+2 ≤ c → n+2 ≤ d →
      active i j l n k →
      ∀ r ∈ addresses (grid i j l n), ¬ interiorOnly i j l n r →
        pairBudget (grid i j l n) k r) :
    inequality a b c d k := by
  apply gap_of_faces _ _ _ _ _ hk
  intro i j l n hi hj hl hn act r hr face
  exact paid _ _ _ (h i j l n hi hj hl hn act r hr face)

#print axioms paid
#print axioms off_two_of_boundary

end Paired.Band
