import Empty
import Phases
namespace Paired.Band

/-- In an interior pair both sides meet the current class. -/
def full (f : Test) (x y : Nat) : Test := fun a b =>
  if a = 0 ∨ b = 0 then 0 else f (x+(a-1)) (y+(b-1))

theorem full_line (f : Test) (x y a b n : Nat) :
    line n (full f x y) (a+1) (b+1) = line n f (x+a) (y+b) := by
  induction n generalizing a with
  | zero => simp [line, full]
  | succ n ih =>
    rw [head, head, ih (a+1)]
    simp [full, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem full_ready (f : Test) (x : Nat) (h : Good f) : Ready (full f x x) := by
  have pos (n u : Nat) : 0 ≤ line n (full f x x) (u+1) (u+1) := by
    rw [full_line]
    exact h _ _
  refine ⟨pos, fun n => Int.add_nonneg ?_ (pos n 0)⟩
  cases n with
  | zero => simp [line, full]
  | succ n =>
    rw [head, last n (full f x x) 1 0]
    simpa [full] using pos n 0

def meet (t : Nat) (f : Test) : Test := fun x y => run t (full f x y)

theorem meet_line (t m : Nat) (f : Test) (x y : Nat) :
    line m (meet t f) x y = meet t (line m f) x y := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [head, ih]
    unfold meet
    rw [← run_add]
    congr 1
    funext a b
    simp only [full, head]
    split
    · simp
    · rw [show y+m+1+(b-1) = y+(b-1)+m+1 by omega,
          show x+1+(a-1) = x+(a-1)+1 by omega]

theorem meet_good (t : Nat) (f : Test) (h : Good f) : Good (meet t f) := by
  intro m x
  rw [meet_line]
  cases t with
  | zero => simp [meet, run, full]
  | succ t => exact run_pos t _ (full_ready _ x (lines_good m f h))

def insideTest (a b c d k : Nat) :=
  meet a (meet b (meet c (meet d (test k)))) 1 1

def bothFull (xs ys : List Nat) (k : Nat) : Int :=
  if 0 ∈ xs ∨ 0 ∈ ys then 0 else test k (1+excess xs) (1+excess ys)

theorem inside_form (a b c d k : Nat) :
    insideTest a b c d k = sumZ a fun u => sumZ b fun v => sumZ c fun w =>
    sumZ d fun z => bothFull [u.1,v.1,w.1,z.1] [u.2,v.2,w.2,z.2] k := by
  unfold insideTest meet full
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
  simp only [bothFull, List.mem_cons, List.not_mem_nil, or_false, excess, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]
  grind

theorem full_hit (xs : List Nat) (len : xs.length = 4) (h : 0 ∉ xs) (i : Nat) :
    hit i xs = if 1+excess xs = i then 1 else 0 := by
  have all : xs.all occupied = true := by
    apply List.all_eq_true.mpr
    intro n hn
    simp [occupied]
    exact fun e => h (e ▸ hn)
  rw [partition_H xs len, shift_term]
  simp [proper, all, Nat.add_comm]

theorem inside_indicator (u v w z : Key) (k : Nat) :
    (part .inside (k+1) (k+1) u v w z : Int) - part .inside k (k+2) u v w z =
    bothFull [u.1,v.1,w.1,z.1] [u.2,v.2,w.2,z.2] k := by
  let xs := [u.1,v.1,w.1,z.1]
  let ys := [u.2,v.2,w.2,z.2]
  have hp : phase u v w z = .inside ↔ ¬ (0 ∈ xs ∨ 0 ∈ ys) := by
    change (if xs.contains 0 && ys.contains 0 then Phase.boundary else
      if xs.contains 0 || ys.contains 0 then .mixed else .inside) = .inside ↔ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]
    grind
  unfold part bothFull
  change _ = if 0 ∈ xs ∨ 0 ∈ ys then 0 else test k (1+excess xs) (1+excess ys)
  by_cases h : 0 ∈ xs ∨ 0 ∈ ys
  · simp only [if_neg (fun e => hp.mp e h), if_pos h]; rfl
  have hx : 0 ∉ xs := fun e => h (.inl e)
  have hy : 0 ∉ ys := fun e => h (.inr e)
  dsimp only [xs] at hx
  dsimp only [ys] at hy
  simp only [if_pos (hp.mpr h), if_neg h, indicator_mul,
    full_hit _ rfl hx, full_hit _ rfl hy, test, atom]
  have mul (x y i j : Nat) :
      (((if x = i then 1 else 0 : Nat) * (if y = j then 1 else 0) : Nat) : Int) =
      (if x = i ∧ y = j then 1 else 0) := by
    by_cases e : x = i <;> by_cases r : y = j <;> simp [e,r]
  rw [mul, mul]

theorem inside_identity (a b c d k : Nat) :
    phaseGap .inside (a,b,c,d) (k+1) = insideTest a b c d k := by
  rw [inside_form]
  simp only [phaseGap, Nat.add_sub_cancel, phaseCount, sumZ_diff, inside_indicator]

theorem inside_nonneg (t : Profile) (k : Nat) :
    0 ≤ phaseGap .inside t (k+1) := by
  rcases t with ⟨a,b,c,d⟩
  rw [inside_identity]
  exact meet_good a _ (meet_good b _ (meet_good c _ (meet_good d _ (test_good k)))) 0 1

#print axioms inside_identity
#print axioms inside_nonneg
end Paired.Band
