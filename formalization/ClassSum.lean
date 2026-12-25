import ClassCover

namespace Paired

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem total_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons b ys ih =>
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add] at *
      exact ih
  | cons a xs ih =>
    change total ys (f a) + total xs (fun x => total ys (f x)) =
      total ys (fun y => f a y + total xs (fun x => f x y))
    rw [ih, total_add]

abbrev Key := Nat × Nat
def key (r : Row) : Key := (r.x, r.y)
def label (w : List Part) : Key := (nx w, ny w)

theorem select_key (ks : List Key) (k : Key) (f : Key → Nat) (nd : ks.Nodup) :
    total ks (fun p => if k = p then f p else 0) =
      if k ∈ ks then f k else 0 := by
  induction ks with
  | nil => simp [total]
  | cons a ks ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp nd
    rw [show ∀ g : Key → Nat, total (a :: ks) g = g a + total ks g from fun _ => rfl, ih ht]
    by_cases h : k = a
    · subst k; simp [ha]
    · simp [h]

theorem fiber (ws : List (List Part)) (r : Row) (f : Key → Nat) :
    total ws (fun w => if label w = key r then f (key r) else 0) =
    ws.countP (fun w => nx w == r.x && ny w == r.y) * f (key r) := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih, List.countP_cons]
    by_cases h : nx w = r.x ∧ ny w = r.y <;>
      simp [label, key, h, Nat.add_mul, Nat.add_comm]

theorem class_sum (t : Nat) (f : Key → Nat) :
    total (rows t) (fun r => r.weight * f (key r)) =
      total (words t) (fun w => f (label w)) := by
  let g := fun (r : Row) (w : List Part) => if label w = key r then f (key r) else 0
  refine Eq.trans (b := total (rows t) (fun r => total (words t) (g r))) ?_ ?_
  · apply total_congr
    intro r hr
    unfold g
    rw [fiber, row_exact t r hr]
  rw [exchange]
  apply total_congr
  intro w hw
  obtain ⟨r, hr, hx, hy⟩ := row_complete t w ((mem_words w t).mp hw)
  have hm : label w ∈ (rows t).map key := List.mem_map.mpr ⟨r,hr,Prod.ext hx hy⟩
  have e := select_key _ (label w) f (show ((rows t).map key).Nodup from row_keys_unique t)
  rw [if_pos hm] at e
  simpa [total, Function.comp_def, g] using e

#print axioms class_sum
end Paired
