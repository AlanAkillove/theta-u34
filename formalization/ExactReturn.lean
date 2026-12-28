import AllRays
import Return
namespace Paired.Band.Critical.Ray

private noncomputable def g (x : Nat) := gap (x+1) (20*x+1) (20*x+1) 100

private theorem cut (p q r s : Nat) (hp : 0<p) (pq : p<q) (qr : q<r) (rs : r<s)
    (a : g p<0) (b : 0≤g q) (c : g r<0) : g s<0 := by
  have e := at_most_three 1 20 20 100 p q r s (by decide) (by decide) (by decide)
    (by decide) hp pq qr rs
  simp only [Nat.one_mul] at e
  exact e a b c

/-- Six endpoint signs and the discrete variation bound determine the whole ray. -/
theorem intervals (x : Nat) (hx : 0<x) :
    gap (x+1) (20*x+1) (20*x+1) 100<0 ↔ (2≤x ∧ x≤17) ∨ 392≤x := by
  have sam (m : Nat) : 576*g m=sample m := sample_eq m
  have h : 0<sample 1 ∧ sample 2<0 ∧ sample 17<0 ∧ 0<sample 18 ∧
      0<sample 391 ∧ sample 392<0 := by decide +kernel
  simp only [← sam] at h
  change g x<0 ↔ _
  constructor
  · intro a
    by_cases e : x=1
    · subst x; omega
    by_cases t : x≤17
    · omega
    by_cases u : 392≤x
    · omega
    by_cases b : x=18
    · subst x; omega
    by_cases c : x=391
    · subst x; omega
    have := cut 2 18 x 391 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) a
    omega
  · rintro (le|le)
    · by_cases e : x=2
      · subst x; omega
      by_cases e : x=17
      · subst x; omega
      apply Int.lt_of_not_ge
      intro b
      have := cut 2 x 17 18 (by omega) (by omega) (by omega) (by omega)
        (by omega) b (by omega)
      omega
    · by_cases e : x=392
      · subst x; omega
      exact cut 2 18 392 x (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)

#print axioms intervals
end Paired.Band.Critical.Ray
