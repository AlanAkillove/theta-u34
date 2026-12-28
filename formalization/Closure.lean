import Permutation
namespace Paired.Band

theorem slice_grid (a b c d r s t u : Nat) (f : Cells → Int) :
    subtotal (grid a b c d) (r,s,t,u) f =
      quad (a,r) (b,s) (c,t) (d,u) (fun p q w z => f (p,q,w,z)) := by
  rw [sub_eq]
  simp only [quad,takeAt,slice,← sum_if]
  simp only [total,grid,sum_flat,List.map_map,Function.comp_def,address,Prod.mk.injEq]
  repeat (apply congrArg List.sum; apply List.map_congr_left; intro _ _)
  grind

theorem inside_funds (a b c d r s t u k : Nat) :
    (row (grid a b c d) k (r,s,t,u)).inside =
      12*funds k (a,r) (b,s) (c,t) (d,u) := by
  simp only [row,slice_grid,inside_cell,funds,quad,at_scale,income]

theorem interleave (a b c d e f g h i j k l : Int) :
    (a+b)+(c+d)+(e+f)+(g+h)+(i+j)+(k+l) = a+c+e+g+i+k+(b+d+f+h+j+l) := by omega

theorem boundary_six (a b c d r s t u k : Nat) :
    (row (grid a b c d) k (r,s,t,u)).boundary =
      six k false (a,r) (b,s) (c,t) (d,u) + six k true (a,r) (b,s) (c,t) (d,u) := by
  simp only [row,slice_grid,expand_dual,joint,six,edge,quad,at_add]
  simp only [at_ex (d,u) (c,t),at_ex (c,t) (b,s),at_ex (d,u) (b,s),
    at_ex (d,u) (a,r),at_ex (c,t) (a,r),at_ex (b,s) (a,r)]
  exact interleave _ _ _ _ _ _ _ _ _ _ _ _

theorem boundary_paid (a b c d k : Nat) (r : Profile) :
    pairBudget (grid a b c d) k r := by
  obtain ⟨i,j,l,n⟩ := r
  have h := all_ledger k (a,i) (b,j) (c,l) (d,n)
  simp only [pairBudget,inside_funds,boundary_six]
  exact ⟨h.2,fun _ => h.1⟩

/-- Log-concavity of the four-class coefficient sequence at all positive
indices other than two. No lower bound on any class size is required. -/
theorem off_two (a b c d k : Nat) (hk : k+1 ≠ 2) :
    0 ≤ (hCoeff a b c d (k+1) : Int) * hCoeff a b c d (k+1) -
      (hCoeff a b c d k : Int) * hCoeff a b c d (k+2) := by
  apply gap_of_pairs a b c d k hk
  intro i j l n _ _ _ _ _ r _ _
  exact boundary_paid i j l n k r

theorem large_block (a b c d k : Nat) :
    0 ≤ localGap (a+2,b+2,c+2,d+2) (k+1) :=
  face_local a b c d k fun r _ _ => paid _ _ _ (boundary_paid a b c d k r)

theorem log_concave (a b c d j : Nat) (hj : 0<j) (hne : j≠2) :
    hNat (a,b,c,d) (j-1) * hNat (a,b,c,d) (j+1) ≤ hNat (a,b,c,d) j ^ 2 := by
  cases j with
  | zero => contradiction
  | succ k =>
    have h := off_two a b c d k hne
    simp only [hNat_eq_hCoeff,Nat.add_sub_cancel,Nat.pow_two]
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.natCast_mul]
    exact Int.le_of_sub_nonneg h

#print axioms large_block
#print axioms log_concave
#print axioms boundary_paid
#print axioms off_two

end Paired.Band
