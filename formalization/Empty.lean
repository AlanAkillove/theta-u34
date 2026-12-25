import Bands
namespace Paired.Band

theorem zero_run (t : Nat) : run t (fun _ _ => 0) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem push (p : Prop) [Decidable p] (t : Nat) (f : Test) :
    (if p then (0:Int) else run t f) = run t (fun x y => if p then 0 else f x y) := by
  by_cases h : p <;> simp [h, zero_run]

def sumZ (n : Nat) (f : Key → Int) : Int :=
  ((words n).map (fun w => f (label w))).sum

theorem run_eq (n : Nat) (f : Test) :
    run n f = sumZ n (fun p => f p.1 p.2) := by
  induction n generalizing f with
  | zero => simp [run, sumZ, words, label, nx, ny]
  | succ n ih =>
    have add (ws : List (List Part)) (a b : List Part → Int) :
        (ws.map (fun w => a w + b w)).sum = (ws.map a).sum + (ws.map b).sum := by
      induction ws with
      | nil => simp
      | cons w ws h => simp only [List.map_cons, List.sum_cons, h]; omega
    rw [run, ih]
    simp only [sumZ, step, words, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, label, nx, ny, add]

theorem sumZ_diff (n : Nat) (f g : Key → Nat) :
    (labelled n f : Int) - labelled n g = sumZ n (fun p => (f p : Int) - g p) := by
  rw [← run_labelled, run_eq]

theorem sumZ_congr (n : Nat) (f g : Key → Int)
    (h : ∀ p, (n = 0 → p = (0,0)) → f p = g p) :
    sumZ n f = sumZ n g := by
  unfold sumZ
  congr 1
  apply List.map_congr_left
  intro w hw
  apply h
  intro hn
  subst n
  simp [words] at hw
  subst w
  rfl

def restricted (xs ys : List Nat) (k : Nat) : Int :=
  if 1 ∈ xs ∨ 1 ∈ ys then 0 else test k (excess xs) (excess ys)

theorem missing_hit (xs : List Nat) (len : xs.length = 4) (h : 0 ∈ xs) (i : Nat) :
    hit i xs = if 1 ∈ xs then 0 else if excess xs = i then 1 else 0 := by
  have miss : xs.all occupied = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have bad := List.all_eq_true.mp he 0 h
    contradiction
  rw [partition_H xs len, shift_term]
  simp only [proper, term, miss, singles]
  by_cases a : 1 ∈ xs <;> simp [a]

theorem restrict_indicator (u v w z : Key) (k : Nat)
    (h : u=(0,0) ∨ v=(0,0) ∨ w=(0,0) ∨ z=(0,0)) :
    (indicator (k+1) (k+1) u v w z : Int) - indicator k (k+2) u v w z =
    restricted [u.1,v.1,w.1,z.1] [u.2,v.2,w.2,z.2] k := by
  have hx : 0 ∈ [u.1,v.1,w.1,z.1] := by rcases h with h|h|h|h <;> simp [h]
  have hy : 0 ∈ [u.2,v.2,w.2,z.2] := by rcases h with h|h|h|h <;> simp [h]
  rw [indicator_mul, indicator_mul]
  simp only [missing_hit _ rfl hx, missing_hit _ rfl hy, restricted, test, atom]
  by_cases a : 1 ∈ [u.1,v.1,w.1,z.1]
  · simp [a]
  by_cases b : 1 ∈ [u.2,v.2,w.2,z.2]
  · simp [b]
  simp only [a,b,if_false, or_self]
  have mul (x y i j : Nat) :
      (((if x = i then 1 else 0 : Nat) * (if y = j then 1 else 0) : Nat) : Int) =
      (if x = i ∧ y = j then 1 else 0) := by
    by_cases e : x = i <;> by_cases r : y = j <;> simp [e,r]
  rw [mul, mul]


def boundaryTest (a b c d k : Nat) :=
  applyClass a (applyClass b (applyClass c (applyClass d (test k)))) 0 0

theorem boundary_form (a b c d k : Nat) :
    boundaryTest a b c d k = sumZ a fun u => sumZ b fun v => sumZ c fun w =>
    sumZ d fun z => restricted [u.1,v.1,w.1,z.1] [u.2,v.2,w.2,z.2] k := by
  unfold boundaryTest applyClass gate
  simp only [push]
  simp only [run_eq]
  apply sumZ_congr
  intro u _
  apply sumZ_congr
  intro v _
  apply sumZ_congr
  intro w _
  apply sumZ_congr
  intro z _
  simp only [restricted, List.mem_cons, List.not_mem_nil, or_false, excess, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
  grind

theorem empty_identity (a b c d k : Nat) (h : a=0 ∨ b=0 ∨ c=0 ∨ d=0) :
    localGap (a,b,c,d) (k+1) = boundaryTest a b c d k := by
  rw [boundary_form]
  simp only [localGap, Nat.add_sub_cancel, block_eq_labelled, labelledBlock, sumZ_diff]
  apply sumZ_congr
  intro u hu
  apply sumZ_congr
  intro v hv
  apply sumZ_congr
  intro w hw
  apply sumZ_congr
  intro z hz
  apply restrict_indicator
  exact h.imp hu (Or.imp hv (Or.imp hw hz))

theorem empty_nonneg (a b c d k : Nat) (h : a=0 ∨ b=0 ∨ c=0 ∨ d=0) :
    0 ≤ localGap (a,b,c,d) (k+1) := by
  rw [empty_identity a b c d k h]
  exact apply_good a _ (apply_good b _ (apply_good c _ (apply_good d _ (test_good k)))) 0 0

#print axioms empty_identity
#print axioms empty_nonneg
end Paired.Band
