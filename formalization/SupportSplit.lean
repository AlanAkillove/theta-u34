import Product
namespace Paired

abbrev Series := Nat → Nat
def noSingle (x : Nat) := x != 1
def occupied (x : Nat) := x != 0
def thick (x : Nat) := occupied x && noSingle x

/-- The first label in each occupied class pays for one rank unit. -/
def excess (xs : List Nat) := (xs.map (fun x => x-1)).sum

theorem size_split (xs : List Nat) : xs.sum = excess xs + support xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [support, excess] at * <;> omega

theorem full_support (xs : List Nat) :
    xs.all occupied = true ↔ support xs = xs.length := by
  rw [support, List.length_filter_eq_length_iff, List.all_eq_true]
  rfl

theorem singles (xs : List Nat) : xs.all noSingle = true ↔ 1 ∉ xs := by
  simp [List.all_eq_true, noSingle]
  exact ⟨fun h e => h 1 e rfl, fun h x hx e => h (e ▸ hx)⟩

theorem thick_split (xs : List Nat) :
    xs.all thick = (xs.all occupied && xs.all noSingle) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [thick, ih, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

def term (p : Nat → Bool) (xs : List Nat) (k : Nat) : Nat :=
  if xs.all p ∧ excess xs = k then 1 else 0

def proper (xs : List Nat) (k : Nat) :=
  if xs.all occupied then 0 else term noSingle xs k

def shift (f : Series) : Series
  | 0 => 0
  | k+1 => f k

theorem partition_P (xs : List Nat) (k : Nat) :
    term noSingle xs k = proper xs k + term thick xs k := by
  unfold proper term
  rw [thick_split]
  by_cases h : xs.all occupied = true <;> simp [h]

theorem shift_term (xs : List Nat) (k : Nat) :
    shift (term occupied xs) k =
      if xs.all occupied ∧ excess xs + 1 = k then 1 else 0 := by
  cases k <;> simp [shift, term]

/-- Only a full support has a rank discount, and that discount is one. -/
theorem partition_H (xs : List Nat) (len : xs.length = 4) (k : Nat) :
    hit k xs = proper xs k + shift (term occupied xs) k := by
  have hs := size_split xs
  have le : support xs ≤ xs.length := List.length_filter_le _ _
  rw [shift_term]
  simp only [hit, beq_iff_eq, defect_spec, cyclic_iff, rank, proper, term,
    full_support, singles]
  by_cases h : support xs = xs.length
  · simp [h, len, show xs.sum - 3 = excess xs + 1 by omega]
  · have d : xs.sum - min (support xs) 3 = excess xs := by omega
    simp [h, d, show ¬4 ≤ support xs by omega]

#print axioms partition_P
#print axioms partition_H
end Paired
