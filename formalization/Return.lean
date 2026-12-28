import Rays
namespace Paired.Band.Critical.Ray

/-- A single unbalanced ray has alternating signs at four increasing points. -/
def sample (x : Nat) := model 41 440 400 99 x

theorem sample_eq (x : Nat) :
    576*gap (x+1) (20*x+1) (20*x+1) 100 = sample x := by
  have e := ray_eq 1 20 20 99 x
  rw [Nat.one_mul] at e
  exact e

theorem alternating :
    0<gap 2 21 21 100 ∧ gap 6 101 101 100<0 ∧
    0<gap 51 1001 1001 100 ∧ gap 401 8001 8001 100<0 := by
  have a : 0<sample 1 ∧ sample 5<0 ∧ 0<sample 50 ∧ sample 400<0 := by decide +kernel
  rw [← sample_eq,← sample_eq,← sample_eq,← sample_eq] at a
  simp only [Nat.reduceMul,Nat.reduceAdd] at a
  omega

theorem no_single_threshold :
    ¬∃ t : Nat, ∀ x : Nat, 0<x → (gap (x+1) (20*x+1) (20*x+1) 100<0 ↔ t≤x) := by
  rintro ⟨t,h⟩
  have u : t≤5 := (h 5 (by decide)).mp alternating.2.1
  exact (Int.not_lt_of_ge (Int.le_of_lt alternating.2.2.1)) ((h 50 (by decide)).mpr (by omega))

#print axioms alternating
#print axioms no_single_threshold
end Paired.Band.Critical.Ray
