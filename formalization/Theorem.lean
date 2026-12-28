import AtTwo
namespace Paired.Band

/-- All positions of the unique singleton in the exceptional profile. -/
def exceptional (t : Profile) : Prop :=
  t=(1,3,3,3) ∨ t=(3,1,3,3) ∨ t=(3,3,1,3) ∨ t=(3,3,3,1)

theorem singleton_clean (t : Profile) (one : hasOne t) (ne : ¬exceptional t) :
    0 ≤ localGap t 2 := by
  apply singleton_of_mixed t 1 one
  obtain ⟨a,b,c,d⟩ := t
  rw [mixed_identity _ _ _ _ _ one]
  change a=1 ∨ b=1 ∨ c=1 ∨ d=1 at one
  simp only [exceptional,Prod.mk.injEq] at ne
  rcases one with h|h|h|h <;> rw [h,op_one] <;> apply three_positive <;> grind

theorem exceptional_value (t : Profile) (h : exceptional t) : localGap t 2 = -27 := by
  have one : hasOne t := by rcases h with rfl|rfl|rfl|rfl <;> simp [hasOne]
  have bz : phaseGap .boundary t 2 = 0 := by simp [phaseGap,boundary_zero t _ _ one]
  have u (f : Test) : meet 1 f=f := by funext x y; simp [meet,run,step,full]
  have z : bounded (test 1) 4 := by
    intro x y g
    simp [test,atom]
    grind
  have v := meet_cut _ 1 (meet_cut _ 2 (meet_cut _ 3 z)) 1 1 (by decide)
  rw [split_local,bz]
  obtain ⟨a,b,c,d⟩ := t
  change phaseGap .inside (a,b,c,d) (1+1) + phaseGap .mixed (a,b,c,d) (1+1) + 0 = _
  rw [inside_identity,mixed_identity _ _ _ _ _ one]
  unfold insideTest
  simp only [exceptional,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    rw [u,op_one,v,defect_value] <;> rfl

theorem local_clean (t : Profile) (k : Nat) (ne : ¬(k+1=2 ∧ exceptional t)) :
    0 ≤ localGap t (k+1) := by
  by_cases big : large t
  · obtain ⟨a,b,c,d⟩ := t
    change 2≤a ∧ 2≤b ∧ 2≤c ∧ 2≤d at big
    obtain ⟨i,rfl⟩ : ∃ i, a=i+2 := ⟨a-2,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j, b=j+2 := ⟨b-2,by omega⟩
    obtain ⟨l,rfl⟩ : ∃ l, c=l+2 := ⟨c-2,by omega⟩
    obtain ⟨n,rfl⟩ : ∃ n, d=n+2 := ⟨d-2,by omega⟩
    exact large_block i j l n k
  by_cases e : k+1=2
  · by_cases zero : hasZero t
    · obtain ⟨a,b,c,d⟩ := t
      exact empty_nonneg a b c d k zero
    have one : hasOne t := by unfold large at big; unfold hasZero at zero; unfold hasOne; omega
    rw [e]
    exact singleton_clean t one (fun h => ne ⟨e,h⟩)
  exact small t k big e

/-- The two conclusions of Theorem 1 in the labelled four-class model. -/
theorem four_paths (t : Profile) (j : Nat) (hj : 0<j) :
    ((j=2 ∧ exceptional t → localGap t j = -27) ∧
      (¬(j=2 ∧ exceptional t) → 0 ≤ localGap t j)) ∧
    (j≠2 → hNat t (j-1) * hNat t (j+1) ≤ hNat t j ^ 2) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨rfl,e⟩
    exact exceptional_value t e
  · cases j with
    | zero => contradiction
    | succ k => exact local_clean t k
  · exact log_concave t.1 t.2.1 t.2.2.1 t.2.2.2 j hj

#print axioms exceptional_value
#print axioms local_clean
#print axioms four_paths

end Paired.Band
