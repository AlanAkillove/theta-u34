import Generating
import Slots
import Phases

namespace Central

structure Piece where
  slots : List Slot
  W : Nat
  D : Nat

def Piece.mass (p : Piece) : Int := ((p.W * p.D : Nat) : Int)
def Piece.mixed (p : Piece) := signedSum p.slots
def Piece.valid (p : Piece) :=
  p.slots.length = 4 ∧ ∀ s ∈ p.slots, s.valid (spanSum p.slots) p.W p.D

theorem sum_mixed (ps : List Piece) (ok : ∀ p ∈ ps, p.valid) :
    0 ≤ 3 * (ps.map Piece.mixed).sum + 2 * (ps.map Piece.mass).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨four,h⟩ := ok p (by simp)
    have b : 0 ≤ 3*p.mixed + 2*p.mass := mixed_signed p.slots p.W p.D four h
    have c := ih (fun q hq => ok q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Signed central differences after multiplying all shares by 12.
Rows must include both ends of any exceptional transfer. -/
structure Layer where
  inside : Int
  mixed : Int
  boundary : Int

def Layer.total (l : Layer) := l.inside + l.mixed + l.boundary

inductive Covered (l : Layer) : Prop where
  | ordinary (ps : List Piece) (ok : ∀ p ∈ ps, p.valid)
      (i : l.inside = (ps.map Piece.mass).sum)
      (m : l.mixed = (ps.map Piece.mixed).sum)
      (b : 0 ≤ l.inside + 3*l.boundary)
  | exceptional (m : 0 ≤ l.inside + 2*l.mixed)
      (b : 0 ≤ l.inside + 2*l.boundary)

theorem layer_nonneg (l : Layer) (h : Covered l) : 0 ≤ l.total := by
  unfold Layer.total
  cases h with
  | ordinary ps ok i m b =>
    have a := sum_mixed ps ok
    rw [← i, ← m] at a
    omega
  | exceptional m b => omega

theorem sum_layers (ls : List Layer) (ok : ∀ l ∈ ls, Central.Covered l) :
    0 ≤ (ls.map Layer.total).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (layer_nonneg l (ok l (by simp)))
      (ih fun t ht => ok t (by simp [ht]))

#print axioms sum_mixed
#print axioms layer_nonneg
#print axioms sum_layers
end Central

namespace Paired
open Central

theorem totals (ls : List Layer) :
    (ls.map Layer.total).sum = (ls.map Layer.inside).sum +
      (ls.map Layer.mixed).sum + (ls.map Layer.boundary).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, Layer.total] at *
    omega

/-- The three signed sums must separately recover the labelled counts.
The scale clears denominators from the two-boundary shares. -/
def Decomposes (t : Profile) (k : Nat) : Prop :=
  ∃ ls : List Layer,
    12 * phaseGap .inside t k = (ls.map Layer.inside).sum ∧
    12 * phaseGap .mixed t k = (ls.map Layer.mixed).sum ∧
    12 * phaseGap .boundary t k = (ls.map Layer.boundary).sum ∧
    ∀ l ∈ ls, Central.Covered l

theorem local_of_layers (t : Profile) (k : Nat) (h : Decomposes t k) :
    0 ≤ localGap t k := by
  obtain ⟨ls,i,m,b,ok⟩ := h
  have pos := sum_layers ls ok
  rw [totals, ← i, ← m, ← b] at pos
  rw [split_local]
  omega

def large (t : Profile) : Prop :=
  2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2

theorem gap_of_layers (a b c d k : Nat) (hk : k+1 ≠ 2)
    (small : ∀ t, ¬ large t → k+1 ≠ 2 → 0 ≤ localGap t (k+1))
    (rows : ∀ t, large t → Decomposes t (k+1)) :
    0 ≤ (hCoeff a b c d (k+1) : Int) * hCoeff a b c d (k+1) -
      (hCoeff a b c d k : Int) * hCoeff a b c d (k+2) := by
  rw [convolution_gap]
  generalize profiles (a,b,c,d) = ts
  induction ts with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    change 0 ≤ weight (a,b,c,d) t * localGap t (k+1) + _
    have hw : 0 ≤ weight (a,b,c,d) t := by
      rcases t with ⟨i,j,l,n⟩
      exact Int.natCast_nonneg _
    apply Int.add_nonneg _ ih
    apply Int.mul_nonneg hw
    by_cases h : large t
    · exact local_of_layers _ _ (rows t h)
    · exact small t h hk

#print axioms local_of_layers
#print axioms gap_of_layers
end Paired
