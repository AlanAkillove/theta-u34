import FullSlope
namespace Paired.Band.Theta.Many

theorem tp_gap {a : Series} (h : TP a) (i : Nat) :
    a i*a (i+2)≤a (i+1)*a (i+1) := by
  have b := h 0 1 (by omega) (i+1) (i+2) (by omega)
  rw [Nat.mul_comm]
  simpa [row] using b

/-- A large defect forces opposite dominance on the two sides of the center. -/
theorem flip_test (a b c x y z L : Nat)
    (f : a*c≤b*b) (p : x*z≤y*y) (mix : x*c≤b*y)
    (bad : (L+1)*(y+b)^2 < (x+a)*(z+c)) :
    0<a ∧ L*c<z ∧ L*x<a := by
  have cross : L*((y+b)*(y+b))<a*z := by
    rw [Nat.pow_two,Nat.add_mul L 1,Nat.one_mul] at bad
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm y b] at bad ⊢
    omega
  have u : b*b≤(y+b)*(y+b) := Nat.mul_le_mul (by omega) (by omega)
  have v : y*y≤(y+b)*(y+b) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · by_cases e : a=0
    · simp [e] at cross
    omega
  · apply Nat.lt_of_not_ge
    intro h
    have t := Nat.mul_le_mul_left L (Nat.le_trans f u)
    rw [Nat.mul_left_comm] at t
    exact Nat.not_le_of_gt cross (Nat.le_trans (Nat.mul_le_mul_left a h) t)
  · apply Nat.lt_of_not_ge
    intro h
    have t := Nat.mul_le_mul_left L (Nat.le_trans p v)
    rw [← Nat.mul_assoc] at t
    exact Nat.not_le_of_gt cross (Nat.le_trans (Nat.mul_le_mul_right z h) t)

def large (ns : List Nat) (j : Nat) :=
    (2*ns.length-2)*(flats ns j).length^2 <
      (flats ns (j-1)).length*(flats ns (j+1)).length

theorem low_flip (ns : List Nat) (i : Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length)
    (low : i+2<ns.length) (bad : large ns (i+1)) :
    0<shift (Arow ns) i ∧ (2*ns.length-3)*Arow ns (i+1)<Prow ns (i+2) ∧
    (2*ns.length-3)*Prow ns i<shift (Arow ns) i := by
  obtain ⟨a,p,t,_⟩ := products ns pos
  have f : shift (Arow ns) i*Arow ns (i+1)≤Arow ns i*Arow ns i := by
    cases i with
    | zero => simp [shift]
    | succ i => exact tp_gap a i
  have g := t i (i+1) (by omega)
  rw [Nat.mul_comm (Arow ns (i+1))] at g
  unfold large at bad
  rw [Nat.add_sub_cancel,two_layers ns i pos (by omega),two_layers ns (i+1) pos (by omega),
    two_layers ns (i+2) pos low,show 2*ns.length-2=2*ns.length-3+1 by omega] at bad
  exact flip_test _ _ _ _ _ _ _ f (tp_gap p i) g bad

#print axioms low_flip
end Paired.Band.Theta.Many
