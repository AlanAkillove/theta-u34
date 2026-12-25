import Generating
import Slots
import MixedOne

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

theorem weighted_on_support (m : Profile) (ts : List Profile) (f : Profile → Int)
    (ok : ∀ t, weight m t ≠ 0 → 0 ≤ f t) : 0 ≤ weighted m ts f := by
  induction ts with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    change 0 ≤ weight m t * f t + _
    apply Int.add_nonneg _ ih
    by_cases z : weight m t = 0
    · simp [z]
    have hw : 0 ≤ weight m t := by
      rcases m with ⟨a,b,c,d⟩
      rcases t with ⟨i,j,l,n⟩
      exact Int.natCast_nonneg _
    exact Int.mul_nonneg hw (ok t z)

theorem empty_inherited (m t : Profile) (zero : hasZero m)
    (nz : weight m t ≠ 0) : hasZero t := by
  rcases m with ⟨a,b,c,d⟩
  rcases t with ⟨i,j,l,n⟩
  simp only [hasZero, weight] at *
  apply Classical.byContradiction
  intro h
  rcases zero with e|e|e|e
  · exact nz (by simp [choose_zero a i (by omega)])
  · exact nz (by simp [choose_zero b j (by omega)])
  · exact nz (by simp [choose_zero c l (by omega)])
  · exact nz (by simp [choose_zero d n (by omega)])

/-- All positive indices, including index two, for the padded model. -/
theorem empty_gap (a b c d k : Nat) (zero : hasZero (a,b,c,d)) :
    0 ≤ (hCoeff a b c d (k+1) : Int) * hCoeff a b c d (k+1) -
      (hCoeff a b c d k : Int) * hCoeff a b c d (k+2) := by
  rw [convolution_gap]
  apply weighted_on_support
  rintro ⟨i,j,l,n⟩ nz
  exact Band.empty_nonneg i j l n k (empty_inherited _ _ zero nz)

/-- Section 4, with no sign assumptions on any other union. -/
theorem small (t : Profile) (k : Nat) (h : ¬ large t) (hk : k+1 ≠ 2) :
    0 ≤ localGap t (k+1) := by
  by_cases z : hasZero t
  · rcases t with ⟨i,j,l,n⟩
    exact Band.empty_nonneg i j l n k z
  have one : hasOne t := by
    unfold hasZero at z
    unfold large at h
    unfold hasOne
    omega
  exact Band.singleton_nonneg t k one hk

theorem large_inherited (m t : Profile) (nz : weight m t ≠ 0) (h : large t) :
    large m := by
  rcases m with ⟨a,b,c,d⟩
  rcases t with ⟨i,j,l,n⟩
  simp only [large, weight] at *
  have lim : i ≤ a ∧ j ≤ b ∧ l ≤ c ∧ n ≤ d := by
    refine ⟨?_,?_,?_,?_⟩
    · exact Nat.le_of_not_gt fun e => nz (by simp [choose_zero a i e])
    · exact Nat.le_of_not_gt fun e => nz (by simp [choose_zero b j e])
    · exact Nat.le_of_not_gt fun e => nz (by simp [choose_zero c l e])
    · exact Nat.le_of_not_gt fun e => nz (by simp [choose_zero d n e])
  omega

/-- In particular, one path can have length one while the other
three lengths are arbitrary. No allocation hypothesis is used. -/
theorem short_class_gap (a b c d k : Nat) (hk : k+1 ≠ 2) (h : ¬ large (a,b,c,d)) :
    0 ≤ (hCoeff a b c d (k+1) : Int) * hCoeff a b c d (k+1) -
      (hCoeff a b c d k : Int) * hCoeff a b c d (k+2) := by
  rw [convolution_gap]
  apply weighted_on_support
  intro t nz
  exact small t k (fun ht => h (large_inherited _ _ nz ht)) hk

theorem gap_of_layers (a b c d k : Nat) (hk : k+1 ≠ 2)
    (rows : ∀ t, large t → Decomposes t (k+1)) :
    0 ≤ (hCoeff a b c d (k+1) : Int) * hCoeff a b c d (k+1) -
      (hCoeff a b c d k : Int) * hCoeff a b c d (k+2) := by
  rw [convolution_gap]
  apply weighted_on_support
  intro t _
  by_cases h : large t
  · exact local_of_layers _ _ (rows t h)
  · exact small t k h hk

#print axioms small
#print axioms short_class_gap
#print axioms empty_gap
#print axioms local_of_layers
#print axioms gap_of_layers
end Paired
