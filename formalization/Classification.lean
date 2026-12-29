import ExactPatterns
namespace Paired.Band.Theta.Many

/-- Characterization of all exceptional sets on the positive coranks.
The input predicate need not be decidable or have a supplied finite support. -/
theorem classification (s M : Nat) (two : 2≤s) (cut : 2*s-2≤M) (S : Nat → Prop) :
    (∃ ns : List Nat, ns.length=s ∧ (∀ x ∈ ns, 0<x) ∧
      ∀ k, 1≤k → (exceeds ns M k ↔ S k)) ↔
    (∀ k, 1≤k → S k → 2≤k ∧ k+2≤s) ∧
    (∀ i j, 1≤i → i≤j → S i → S j → j≤i+1) := by
  constructor
  · rintro ⟨ns,l,p,h⟩
    have big := fun k pk sk => to_large (ns:=ns) (M:=M) (by omega) ((h k pk).mpr sk)
    constructor
    · intro k pk sk
      have := large_range ns p (by omega) k pk (big k pk sk)
      omega
    · intro i j pi ij si sj
      exact large_near ns p (by omega) i j pi ij (big _ pi si) (big _ (by omega) sj)
  rintro ⟨range,near⟩
  by_cases pair : ∃ i, 1≤i ∧ S i ∧ S (i+1)
  · obtain ⟨i,pi,si,sj⟩ := pair
    have a := range i pi si
    have b := range (i+1) (by omega) sj
    obtain ⟨ns,l,p,h⟩ := exact_two s i M a.1 (by omega) cut
    refine ⟨ns,l,p,?_⟩
    intro k pk
    rw [h k pk]
    constructor
    · rintro (rfl|rfl)
      · exact si
      · exact sj
    · intro sk
      by_cases u : k≤i
      · have := near k (i+1) pk (by omega) sk sj
        omega
      · have := near i k pi (by omega) si sk
        omega
  by_cases some : ∃ i, 1≤i ∧ S i
  · obtain ⟨i,pi,si⟩ := some
    have a := range i pi si
    obtain ⟨ns,l,p,h⟩ := exact_one s i M a.1 a.2 cut
    refine ⟨ns,l,p,?_⟩
    intro k pk
    rw [h k pk]
    constructor
    · rintro rfl; exact si
    · intro sk
      by_cases u : k<i
      · have := near k i pk (by omega) sk si
        exact False.elim (pair ⟨k,pk,sk,by rwa [show k+1=i by omega]⟩)
      by_cases v : i<k
      · have := near i k pi (by omega) si sk
        exact False.elim (pair ⟨i,pi,si,by rwa [show i+1=k by omega]⟩)
      omega
  obtain ⟨ns,l,p,h⟩ := exact_none s M two
  exact ⟨ns,l,p,fun k pk => ⟨fun bad => False.elim (h k pk bad),
    fun sk => False.elim (some ⟨k,pk,sk⟩)⟩⟩

#print axioms classification
end Paired.Band.Theta.Many
