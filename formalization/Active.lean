import Range
namespace Paired.Band

/-- The only indices where a large union still needs a row bound.
k is one less than the tested index. -/
def active (a b c d k : Nat) : Prop :=
  2 ≤ k ∧ a+b+c+d+8 ≤ 2*(k+1)+6 ∧ k ≤ ceiling (a+2) (b+2) (c+2) (d+2)

/-- The fixed layers have already been constructed. A row away from
all four lower faces has no one-sided endpoints to charge. -/
def faceBound (a b c d k : Nat) :=
  ∀ r ∈ addresses (grid a b c d), ¬ interiorOnly a b c d r →
    0 ≤ (row (grid a b c d) k r).total

theorem layers_sum (a b c d k : Nat) :
    ((layers a b c d k).map Central.Layer.total).sum =
      12 * localGap (a+2,b+2,c+2,d+2) (k+1) := by
  obtain ⟨i,m,b'⟩ := recover_rows a b c d k
  rw [totals, ← i, ← m, ← b', split_local]
  omega

theorem face_local (a b c d k : Nat) (h : faceBound a b c d k) :
    0 ≤ localGap (a+2,b+2,c+2,d+2) (k+1) := by
  have z : ∀ l ∈ layers a b c d k, 0 ≤ l.total := by
    intro l hl
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    by_cases clean : interiorOnly a b c d r
    · exact Central.layer_nonneg _ (interior_row a b c d k r clean)
    · exact h r hr clean
  have pos : 0 ≤ ((layers a b c d k).map Central.Layer.total).sum := by
    generalize layers a b c d k = ls at *
    induction ls with
    | nil => exact Int.le_refl _
    | cons l ls ih =>
      exact Int.add_nonneg (z l (by simp)) (ih (fun x hx => z x (by simp [hx])))
  rw [layers_sum] at pos
  omega

theorem active_local (a b c d k : Nat) (hk : k+1 ≠ 2)
    (h : active a b c d k → faceBound a b c d k) :
    0 ≤ localGap (a+2,b+2,c+2,d+2) (k+1) := by
  by_cases low : 2*(k+1)+6 < a+b+c+d+8
  · exact below _ _ _ _ _ (by omega)
  by_cases upper : ceiling (a+2) (b+2) (c+2) (d+2) < k
  · exact high _ _ _ _ _ upper
  by_cases z : k=0
  · subst k; exact index_one _ _ _ _ (by simp [large])
  exact face_local _ _ _ _ _ (h ⟨by omega,by omega,by omega⟩)

theorem ceiling_mono (a b c d i j l n : Nat) (ha : i ≤ a) (hb : j ≤ b)
    (hc : l ≤ c) (hd : n ≤ d) : ceiling i j l n ≤ ceiling a b c d := by
  unfold ceiling
  omega

theorem smaller (a b c d i j l n : Nat) (nz : weight (a,b,c,d) (i,j,l,n) ≠ 0) :
    i ≤ a ∧ j ≤ b ∧ l ≤ c ∧ n ≤ d := by
  unfold weight at nz
  refine ⟨?_,?_,?_,?_⟩
  · exact Nat.le_of_not_gt fun e => nz (by simp [choose_zero a i e])
  · exact Nat.le_of_not_gt fun e => nz (by simp [choose_zero b j e])
  · exact Nat.le_of_not_gt fun e => nz (by simp [choose_zero c l e])
  · exact Nat.le_of_not_gt fun e => nz (by simp [choose_zero d n e])

def inequality (a b c d k : Nat) : Prop :=
  0 ≤ (hCoeff a b c d (k+1) : Int) * hCoeff a b c d (k+1) -
      (hCoeff a b c d k : Int) * hCoeff a b c d (k+2)

theorem tail_gap (a b c d k : Nat) (h : ceiling a b c d < k) :
    inequality a b c d k := by
  unfold inequality
  rw [convolution_gap]
  apply weighted_on_support
  rintro ⟨i,j,l,n⟩ nz
  obtain ⟨ha,hb,hc,hd⟩ := smaller _ _ _ _ _ _ _ _ nz
  exact high i j l n k (Nat.lt_of_le_of_lt (ceiling_mono _ _ _ _ _ _ _ _ ha hb hc hd) h)

theorem first_gap (a b c d : Nat) : inequality a b c d 0 := by
  unfold inequality
  rw [convolution_gap]
  apply weighted_on_support
  rintro ⟨i,j,l,n⟩ _
  by_cases big : large (i,j,l,n)
  · exact index_one i j l n big
  · exact small _ 0 big (by decide)

theorem gap_of_faces (a b c d k : Nat) (hk : k+1 ≠ 2)
    (h : ∀ i j l n, i+2 ≤ a → j+2 ≤ b → l+2 ≤ c → n+2 ≤ d →
      active i j l n k → faceBound i j l n k) :
    inequality a b c d k := by
  unfold inequality
  rw [convolution_gap]
  apply weighted_on_support
  rintro ⟨i,j,l,n⟩ nz
  by_cases big : large (i,j,l,n)
  · obtain ⟨ha,hb,hc,hd⟩ := smaller _ _ _ _ _ _ _ _ nz
    simp only [large] at big
    rw [show (i,j,l,n) = (i-2+2,j-2+2,l-2+2,n-2+2) by
      simp [Nat.sub_add_cancel big.1, Nat.sub_add_cancel big.2.1,
        Nat.sub_add_cancel big.2.2.1,Nat.sub_add_cancel big.2.2.2]]
    exact active_local _ _ _ _ _ hk (h _ _ _ _ (by omega) (by omega) (by omega) (by omega))
  · exact small _ _ big hk

#print axioms layers_sum
#print axioms first_gap
#print axioms tail_gap
#print axioms gap_of_faces

end Paired.Band
