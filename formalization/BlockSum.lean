import ClassSum
import Cyclic

namespace Paired

def labelled (t : Nat) (f : Key → Nat) :=
  total (words t) fun w => f (label w)

theorem classTotal_eq (t : Nat) (f : Key → Nat) :
    classTotal t f = labelled t f := class_sum t f

def labelledBlock (t : Profile) (i j : Nat) :=
  let (a,b,c,d) := t
  labelled a fun u => labelled b fun v =>
    labelled c fun w => labelled d (indicator i j u v w)

theorem block_eq_labelled (t : Profile) (i j : Nat) :
    block t i j = labelledBlock t i j := by
  rcases t with ⟨a,b,c,d⟩
  simp only [block, labelledBlock, classTotal_eq]

def hasDefect (xs : List Nat) (d : Nat) : Prop :=
  cyclic xs ∧ xs.sum - rank xs = d

theorem indicator_spec (i j : Nat) (u v w z : Key) :
    indicator i j u v w z = 1 ↔
    hasDefect [u.1,v.1,w.1,z.1] i ∧ hasDefect [u.2,v.2,w.2,z.2] j := by
  simp [indicator, hasDefect, defect_spec, and_assoc]

/-- An ordered pair covering a fixed union is specified by one word
    per class. The sum ranges over labelled words without multiplicities. -/
def byWords (m : Profile) (i j : Nat) : Int :=
  weighted m (profiles m) fun t => ↑(labelledBlock t i j)

theorem coeff_eq_byWords (m : Profile) (i j : Nat) :
    coeff m i j = byWords m i j := by
  simp only [coeff, byWords, block_eq_labelled]

theorem gap_from_words (m : Profile) (k : Nat) (h : Nat → Int)
    (pair : ∀ i j, h i * h j = byWords m i j) :
    h (k+1) * h (k+1) - h k * h (k+2) =
      weighted m (profiles m) (fun t => localGap t (k+1)) :=
  gap_from_coefficients m k h fun i j => (pair i j).trans (coeff_eq_byWords m i j).symm

#print axioms block_eq_labelled
#print axioms indicator_spec
#print axioms coeff_eq_byWords
#print axioms gap_from_words
end Paired
