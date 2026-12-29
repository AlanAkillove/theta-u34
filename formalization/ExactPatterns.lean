import UnitTail
import PowerPaths
namespace Paired.Band.Theta.Many

def exceeds (ns : List Nat) (M j : Nat) :=
    M*(flats ns j).length^2 < (flats ns (j-1)).length*(flats ns (j+1)).length

theorem to_large {ns : List Nat} {M j : Nat} (big : 2*ns.length-2≤M)
    (e : exceeds ns M j) : large ns j :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ big) e

/-- A balanced bundle with a nonempty tail of direct edges has just one
possible exceptional index, independent of the number of direct edges. -/
theorem one_possible (ns : List Nat) (m t M k : Nat) (h : 0<ns.length)
    (hm : 0<m) (big : ∀ n ∈ ns, m≤n) (small : ns.sum≤(2*ns.length-1)*m)
    (cut : 2*ns.length≤M) (pk : 1≤k)
    (bad : exceeds (ns++List.replicate (t+1) 1) M k) : k=ns.length-1 := by
  have p : ∀ n ∈ ns, 0<n := fun n e => Nat.lt_of_lt_of_le hm (big n e)
  have a : ∀ n ∈ ns++[1], 0<n := by intro n e; simp at e; grind
  have b : 2≤(ns++[1]).length := by simp; omega
  unfold exceeds at bad
  rw [pad ns t _ p,pad ns t _ p,pad ns t _ p] at bad
  have z := to_large (ns:=ns++[1]) (M:=M) (j:=k) (by simp; omega) bad
  have r := large_range _ a b k pk z
  simp only [List.length_append,List.length_cons,List.length_nil] at r
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  have q := (low_flip _ i a b (by simp; omega) z).2.1
  unfold Arow Prow at q
  have len : 2*(ns++[1]).length-3=2*ns.length-1 := by simp; omega
  rw [one_tail _ _ (Or.inl rfl),one_tail _ _ (Or.inr rfl),len] at q
  exact Nat.not_lt_of_ge (short_comparison ns m (i+1) hm big (by omega) small) q

theorem exact_one (s j M : Nat) (hj : 2≤j) (hs : j+2≤s) (cut : 2*s-2≤M) :
    ∃ ns : List Nat, ns.length=s ∧ (∀ x ∈ ns, 0<x) ∧
      ∀ k, 1≤k → (exceeds ns M k ↔ k=j) := by
  let t := s-(j+2)
  let ms := List.replicate (t+1) 1
  let m := M*cost (j+1) (j+1) ms+2
  let ns := List.replicate (j+1) m
  have l : ns.length=j+1 := by simp [ns]
  have v : ns.sum=(j+1)*m := by simp [ns,List.sum_replicate_nat]
  have pm : 2≤m := by unfold m; omega
  have p : ∀ x ∈ ms, 0<x := by intro x e; simp [ms] at e; omega
  have a : ∀ x ∈ ns, m≤x := by intro x e; simp [ns] at e; omega
  have f := forced ns ms m (j+1) M (by omega) (by simp [ms]) p pm a
    (by omega) (by rw [l]; unfold m; omega)
  rw [l,show j+1-1=j by omega,show j+1-2=j-1 by omega] at f
  refine ⟨ns++ms,?_,?_,?_⟩
  · simp [l,ms,t]; omega
  · intro x hx
    rcases List.mem_append.mp hx with u|u
    · have := a x u; omega
    · exact p x u
  intro k pk
  constructor
  · intro bad
    have e := one_possible ns m t M k (by omega) (by omega) a
      (by rw [v]; exact Nat.mul_le_mul_right _ (by omega)) (by omega) pk bad
    omega
  · rintro rfl; exact f

theorem exact_two (s j M : Nat) (hj : 2≤j) (hs : j+3≤s) (cut : 2*s-2≤M) :
    ∃ ns : List Nat, ns.length=s ∧ (∀ x ∈ ns, 0<x) ∧
      ∀ k, 1≤k → (exceeds ns M k ↔ k=j ∨ k=j+1) := by
  obtain ⟨r,rfl⟩ : ∃ r, j=r+2 := ⟨j-2,by omega⟩
  let ms := List.replicate (s-(r+4)) 1
  have p : ∀ x ∈ ms, 0<x := by intro x e; simp [ms] at e; omega
  obtain ⟨N,f⟩ := power_pair r ms (by simp [ms]; omega) p M
  let t := N+1
  let ns := List.replicate (r+3) (t^4) ++ t^3::ms
  have l : ns.length=s := by simp [ns,ms]; omega
  have a : ∀ x ∈ ns, 0<x := by
    intro x hx
    simp [ns] at hx
    rcases hx with h|h|h
    · subst x; exact Nat.pow_pos (by unfold t; omega)
    · subst x; exact Nat.pow_pos (by unfold t; omega)
    · exact p x h
  obtain ⟨u,v⟩ := f t (by unfold t; omega)
  have b : exceeds ns M (r+2) := u
  have c : exceeds ns M (r+3) := v
  have d : 2*ns.length-2≤M := by omega
  refine ⟨ns,l,a,?_⟩
  intro k pk
  constructor
  · intro w
    by_cases h : k≤r+2
    · have := large_near ns a (by omega) k (r+3) pk (by omega) (to_large d w) (to_large d c)
      omega
    · have := large_near ns a (by omega) (r+2) k (by omega) (by omega) (to_large d b) (to_large d w)
      omega
  · rintro (rfl|rfl)
    · exact b
    · exact c

theorem exact_none (s M : Nat) (hs : 2≤s) :
    ∃ ns : List Nat, ns.length=s ∧ (∀ x ∈ ns, 0<x) ∧
      ∀ k, 1≤k → ¬exceeds ns M k := by
  let ns := List.replicate s 1
  have l : ns.length=s := by simp [ns]
  have u : ns.sum=s := by simp [ns,List.sum_replicate_nat]
  refine ⟨ns,l,?_,?_⟩
  · intro x e; simp [ns] at e; omega
  intro k pk bad
  have ne : (flats ns (k+1)).length≠0 := by
    intro e; unfold exceeds at bad; simp [e] at bad
  have := available ns k (by omega) ne
  omega

#print axioms one_possible
#print axioms exact_one
#print axioms exact_two
#print axioms exact_none
end Paired.Band.Theta.Many
