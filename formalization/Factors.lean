import Convolution
namespace Paired

theorem bin_point (n a : Nat) :
    bin n (fun x => if x = a then 1 else 0) = choose n a := by
  have aux (d : Nat) :
      total (List.range d) (fun x => choose n x * (if x = a then 1 else 0)) =
        if a < d then choose n a else 0 := by
    induction d with
    | zero => simp [total]
    | succ d ih =>
      unfold total at *
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      by_cases e : d = a
      · subst d; simp
      · have h : a < d+1 ↔ a < d := by omega
        simp [e, h]
  rw [bin, aux]
  split
  · rfl
  · exact (choose_zero n a (by omega)).symm

theorem bin_empty (n : Nat) : bin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin_succ, ih]

/-- The unique positive occupancy of excess k is k+1. -/
theorem positive_factor (m k : Nat) :
    localSeries occupied m k = choose m (k+1) := by
  rw [← bin_point, localSeries, collect]
  apply congrArg (bin m)
  funext x
  have e : (x ≠ 0 ∧ x-1 = k) ↔ x = k+1 := by omega
  simp [term, occupied, excess, e]

theorem thick_factor (m k : Nat) :
    localSeries thick m k = if 2 ≤ k+1 then choose m (k+1) else 0 := by
  by_cases h : 2 ≤ k+1
  · rw [if_pos h, ← bin_point, localSeries, collect]
    apply congrArg (bin m)
    funext x
    have e : ((x ≠ 0 ∧ x ≠ 1) ∧ x-1 = k) ↔ x = k+1 := by omega
    simp [term, thick, occupied, noSingle, excess, e]
  · rw [if_neg h, ← bin_empty m, localSeries, collect]
    apply congrArg (bin m)
    funext x
    simp [term, thick, occupied, noSingle, excess]
    omega

theorem free_factor (m k : Nat) :
    localSeries noSingle m k = if k = 0 then 1 else localSeries thick m k := by
  by_cases h : k = 0
  · subst k
    have e : localSeries noSingle m 0 = choose m 0 := by
      rw [← bin_point, localSeries, collect]
      apply congrArg (bin m)
      funext x
      have e : (x ≠ 1 ∧ x-1 = 0) ↔ x = 0 := by omega
      simp [term, noSingle, excess, e]
    simp [e, choose]
  · rw [if_neg h, thick_factor, if_pos (by omega), ← bin_point, localSeries, collect]
    apply congrArg (bin m)
    funext x
    have e : (x ≠ 1 ∧ x-1 = k) ↔ x = k+1 := by omega
    simp [term, noSingle, excess, e]

#print axioms positive_factor
#print axioms thick_factor
#print axioms free_factor
end Paired
