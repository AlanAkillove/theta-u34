import UnionClass
namespace Paired

theorem bin_mul (n : Nat) (f : Nat → Nat) (c : Nat) :
    bin n (fun x => f x * c) = bin n f * c := by
  induction n generalizing f with
  | zero => simp [bin, total, choose]
  | succ n ih => rw [bin_succ, bin_succ n f, ih, ih, Nat.add_mul]

theorem both_factor (n : Nat) (f g : Nat → Nat) :
    bothSum n (fun p => f p.1 * g p.2) = bin n f * bin n g := by
  have h (x : Nat) : bin n (fun y => f x * g y) = f x * bin n g := by
    simp only [Nat.mul_comm (f x), bin_mul]
  simp only [bothSum, h, bin_mul]

theorem labelled_add (n : Nat) (f g : Key → Nat) :
    labelled n (fun p => f p + g p) = labelled n f + labelled n g := by
  simp only [labelled, total_add]

theorem labelled_bin (t n : Nat) (f : Key → Nat → Nat) :
    labelled t (fun p => bin n (f p)) = bin n (fun x => labelled t (fun p => f p x)) := by
  induction n generalizing f with
  | zero =>
    have z (g : Nat → Nat) : bin 0 g = g 0 := by simp [bin, total, choose]
    simp only [z]
  | succ n ih =>
    simp only [bin_succ, labelled_add]
    rw [ih f, ih (fun p x => f p (x+1))]

def hit (i : Nat) (xs : List Nat) := if defect xs == some i then 1 else 0

def hNat (m : Profile) (i : Nat) :=
  let (a,b,c,d) := m
  bin a fun u => bin b fun v => bin c fun w => bin d fun z => hit i [u,v,w,z]

def packed (m : Profile) (i j : Nat) :=
  let (a,b,c,d) := m
  bin a fun u => bin b fun v => bin c fun w => bin d fun z =>
    labelledBlock (u,v,w,z) i j

theorem indicator_mul (i j : Nat) (u v w z : Key) :
    indicator i j u v w z = hit i [u.1,v.1,w.1,z.1] * hit j [u.2,v.2,w.2,z.2] := by
  unfold hit indicator
  split <;> split <;> split <;> simp_all

theorem packed_product (m : Profile) (i j : Nat) :
    hNat m i * hNat m j = packed m i j := by
  rcases m with ⟨a,b,c,d⟩
  let q := bothSum a fun u => bothSum b fun v =>
    bothSum c fun w => bothSum d (indicator i j u v w)
  refine Eq.trans (b := q) ?_ ?_
  · unfold q
    unfold hNat
    simp only [show ∀ u v w, indicator i j u v w =
      fun z => hit i [u.1,v.1,w.1,z.1] * hit j [u.2,v.2,w.2,z.2] from
      fun u v w => funext (indicator_mul i j u v w), ← both_factor]
  · unfold q
    simp only [union_class, grouped, labelled_bin, packed, labelledBlock]

theorem total_flat {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at *
    rw [ih]

theorem total_scale {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    c * total xs f = total xs (fun x => c * f x) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [Nat.mul_add, ih]

theorem lift_total (xs : List Profile) (f : Profile → Nat) :
    (total xs f : Int) = (xs.map fun t => (f t : Int)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.natCast_add] at *
    rw [ih]

def ways (m t : Profile) : Nat :=
  let (a,b,c,d) := m
  let (i,j,k,l) := t
  choose a i * choose b j * choose c k * choose d l

theorem total_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  simp [total, Function.comp_def]

theorem packed_coeff (m : Profile) (i j : Nat) :
    (packed m i j : Int) = coeff m i j := by
  have e : packed m i j =
      total (profiles m) (fun t => ways m t * labelledBlock t i j) := by
    rcases m with ⟨a,b,c,d⟩
    simp only [packed, bin, profiles, total_flat, total_map, ways, total_scale, Nat.mul_assoc]
  rw [e, lift_total, coeff_eq_byWords]
  simp only [byWords, weighted, Int.natCast_mul, ways, weight]

def h (m : Profile) (i : Nat) : Int := ↑(hNat m i)

theorem pair_identity (m : Profile) (i j : Nat) :
    h m i * h m j = coeff m i j := by
  rw [h, h, ← Int.natCast_mul, packed_product, packed_coeff]

theorem gap_identity (m : Profile) (k : Nat) :
    h m (k+1) * h m (k+1) - h m k * h m (k+2) =
      weighted m (profiles m) (fun t => localGap t (k+1)) :=
  gap_from_coefficients m k (h m) (pair_identity m)

#print axioms packed_product
#print axioms pair_identity
#print axioms gap_identity
end Paired
