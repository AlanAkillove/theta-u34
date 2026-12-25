import Oriented
namespace Paired.Band

theorem swapZ (n : Nat) (f : Key → Int) :
    sumZ n f = sumZ n (fun p => f (p.2,p.1)) := by
  have swap (m : Nat) (g : Test) :
      run m g = run m (fun x y => g y x) := by
    induction m generalizing g with
    | zero => rfl
    | succ m ih =>
      rw [run, run, ih (step g)]
      congr 1
      funext a b
      simp only [step]
      omega
  simpa only [run_eq] using swap n (fun x y => f (x,y))

theorem sumZ_add (n : Nat) (f g : Key → Int) :
    sumZ n (fun p => f p + g p) = sumZ n f + sumZ n g := by
  simpa only [run_eq] using run_add n (fun x y => f (x,y)) (fun x y => g (x,y))

def over (a b c d : Nat) (f : Key → Key → Key → Key → Int) :=
  sumZ a fun u => sumZ b fun v => sumZ c fun w => sumZ d (f u v w)

theorem swap_over (a b c d : Nat) (f : Key → Key → Key → Key → Int) :
    over a b c d f = over a b c d (fun u v w z =>
      f (u.2,u.1) (v.2,v.1) (w.2,w.1) (z.2,z.1)) := by
  unfold over
  rw [swapZ a]
  apply sumZ_congr
  intro u _
  rw [swapZ b]
  apply sumZ_congr
  intro v _
  rw [swapZ c]
  apply sumZ_congr
  intro w _
  exact swapZ d _

def leftSide (f : Test) (xs ys : List Nat) :=
  if 0 ∈ xs ∨ 1 ∈ ys then (0:Int) else f (excess xs) (excess ys)

def leftSum (a b c d : Nat) (f : Test) :=
  over a b c d fun u v w z => leftSide f [u.1,v.1,w.1,z.1] [u.2,v.2,w.2,z.2]

theorem left_form (a b c d : Nat) (f : Test) :
    op a (op b (op c (op d f))) 0 0 = leftSum a b c d f := by
  unfold leftSum over op orient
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
  simp only [leftSide, List.mem_cons, List.not_mem_nil, or_false, excess, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
  grind

def first (k : Nat) : Test := fun x y => test k (x+1) y
def second (k : Nat) : Test := fun x y => test k y (x+1)

theorem sum_sides (a b c d k : Nat) :
    leftSum a b c d (sides k) = leftSum a b c d (first k) + leftSum a b c d (second k) := by
  have h (xs ys : List Nat) :
      leftSide (sides k) xs ys = leftSide (first k) xs ys + leftSide (second k) xs ys := by
    unfold leftSide
    split <;> rfl
  simp only [leftSum,over,h,sumZ_add]


theorem one_congr (n : Nat) (f g : Key → Int)
    (h : ∀ p, (n = 1 → (p.1=0 ∨ p.1=1) ∧ (p.2=0 ∨ p.2=1)) → f p = g p) :
    sumZ n f = sumZ n g := by
  unfold sumZ
  congr 1
  apply List.map_congr_left
  intro w hw
  apply h
  intro e
  rw [mem_words, e] at hw
  have a := sizes w
  unfold label
  dsimp
  omega

theorem pair_eval (x y k : Nat) :
    (((if x = k+1 then 1 else 0 : Nat) * (if y = k+1 then 1 else 0) : Nat) : Int) -
      (((if x = k then 1 else 0 : Nat) * (if y = k+2 then 1 else 0) : Nat) : Int) =
      test k x y := by
  have mul (i j : Nat) :
      (((if x = i then 1 else 0 : Nat) * (if y = j then 1 else 0) : Nat) : Int) =
      (if x = i ∧ y = j then 1 else 0) := by
    by_cases e : x = i <;> by_cases r : y = j <;> simp [e,r]
  rw [mul, mul]
  rfl

theorem mixed_terms (u v w z : Key) (k : Nat)
    (hx : 0 ∈ [u.1,v.1,w.1,z.1] ∨ 1 ∈ [u.1,v.1,w.1,z.1])
    (hy : 0 ∈ [u.2,v.2,w.2,z.2] ∨ 1 ∈ [u.2,v.2,w.2,z.2]) :
    (part .mixed (k+1) (k+1) u v w z : Int) - part .mixed k (k+2) u v w z =
    leftSide (first k) [u.1,v.1,w.1,z.1] [u.2,v.2,w.2,z.2] +
    leftSide (second k) [u.2,v.2,w.2,z.2] [u.1,v.1,w.1,z.1] := by
  let xs := [u.1,v.1,w.1,z.1]
  let ys := [u.2,v.2,w.2,z.2]
  have eq : phase u v w z = .mixed ↔
      (0 ∉ xs ∧ 0 ∈ ys) ∨ (0 ∈ xs ∧ 0 ∉ ys) := by
    change (if xs.contains 0 && ys.contains 0 then Phase.boundary else
      if xs.contains 0 || ys.contains 0 then .mixed else .inside) = .mixed ↔ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]
    grind
  change 0 ∈ xs ∨ 1 ∈ xs at hx
  change 0 ∈ ys ∨ 1 ∈ ys at hy
  unfold part
  split
  next h =>
    rw [indicator_mul, indicator_mul]
    change ((hit (k+1) xs * hit (k+1) ys : Nat) : Int) - ((hit k xs * hit (k+2) ys : Nat) : Int) =
      leftSide (first k) xs ys + leftSide (second k) ys xs
    rcases eq.mp h with ⟨a,b⟩ | ⟨a,b⟩
    · rw [full_hit xs rfl a, full_hit xs rfl a, missing_hit ys rfl b, missing_hit ys rfl b]
      by_cases single : 1 ∈ ys
      · simp [leftSide, single, b]
      simp only [leftSide, a,b,single, false_or, true_or, if_true, if_false,
        Int.add_zero, pair_eval, first, Nat.add_comm 1 (excess xs)]
    · rw [missing_hit xs rfl a, missing_hit xs rfl a, full_hit ys rfl b, full_hit ys rfl b]
      by_cases single : 1 ∈ xs
      · simp [leftSide, single, a]
      simp only [leftSide, a,b,single, false_or, true_or, if_true, if_false,
        Int.zero_add, pair_eval, second, Nat.add_comm 1 (excess ys)]
  next h =>
    have x : 0 ∈ xs ∨ 1 ∈ ys := by grind
    have y : 0 ∈ ys ∨ 1 ∈ xs := by grind
    change (0:Int) - 0 = leftSide (first k) xs ys + leftSide (second k) ys xs
    simp only [leftSide, if_pos x, if_pos y]
    rfl


theorem mixed_identity (a b c d k : Nat) (one : hasOne (a,b,c,d)) :
    phaseGap .mixed (a,b,c,d) (k+1) = op a (op b (op c (op d (sides k)))) 0 0 := by
  rw [left_form, sum_sides]
  unfold leftSum
  rw [swap_over a b c d (fun u v w z =>
    leftSide (second k) [u.1,v.1,w.1,z.1] [u.2,v.2,w.2,z.2])]
  simp only [phaseGap, phaseCount, Nat.add_sub_cancel, sumZ_diff, over]
  rw [← sumZ_add]
  apply one_congr
  intro u hu
  rw [← sumZ_add]
  apply one_congr
  intro v hv
  rw [← sumZ_add]
  apply one_congr
  intro w hw
  rw [← sumZ_add]
  apply one_congr
  intro z hz
  change a=1 ∨ b=1 ∨ c=1 ∨ d=1 at one
  apply mixed_terms <;> simp only [List.mem_cons, List.not_mem_nil] <;> grind

theorem mixed_singleton (t : Profile) (k : Nat) (one : hasOne t) (hk : k+1 ≠ 2) :
    0 ≤ phaseGap .mixed t (k+1) := by
  rcases t with ⟨a,b,c,d⟩
  rw [mixed_identity _ _ _ _ _ one]
  change a=1 ∨ b=1 ∨ c=1 ∨ d=1 at one
  rcases one with h|h|h|h <;> rw [h,op_one] <;> exact sides_nonneg _ _ _ _ hk

theorem singleton_nonneg (t : Profile) (k : Nat) (one : hasOne t) (hk : k+1 ≠ 2) :
    0 ≤ localGap t (k+1) :=
  singleton_of_mixed t k one (mixed_singleton t k one hk)

#print axioms mixed_identity
#print axioms mixed_singleton
#print axioms singleton_nonneg

end Paired.Band
