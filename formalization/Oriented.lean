import Singleton
namespace Paired.Band

def dir (f : Test) : Test := fun x y => f x (y+1)

theorem line_dir (m : Nat) (f : Test) : line m (dir f) = dir (line m f) := by
  funext x y
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    unfold dir at *
    rw [head, ih, head]
    rw [show y+m+1+1 = y+1+m+1 by omega]

/-- The first side meets the class, the second avoids singletons. -/
def orient (f : Test) (x y : Nat) : Test := fun a b =>
  if a = 0 ∨ b = 1 then 0 else f (x+(a-1)) (y+(b-1))

theorem orient_line (f : Test) (x y a b n : Nat) :
    line n (orient f x y) (a+1) (b+2) = line n f (x+a) (y+(b+1)) := by
  induction n generalizing a with
  | zero => simp [line, orient]
  | succ n ih =>
    rw [head, head, ih (a+1)]
    simp [orient, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    omega

theorem orient_edge (f : Test) (x y n : Nat) :
    line (n+1) (orient f x y) 1 1 = line n f x (y+1) := by
  rw [last, orient_line f x y 0 0]
  simp [orient]

theorem orient_ready (f : Test) (x : Nat) (h : Good f)
    (d : ∀ n, 0 ≤ line n f x (x+1)) : Ready (orient f x x) := by
  have pos (n u : Nat) : 0 ≤ line n (orient f x x) (u+1) (u+1) := by
    match u, n with
    | 0, 0 => simp [line, orient]
    | 0, n+1 => rw [orient_edge]; exact d _
    | u+1, n => rw [orient_line f x x (u+1) u]; exact h _ _
  refine ⟨pos, fun n => ?_⟩
  cases n with
  | zero => simpa [line, orient] using (show 0 ≤ f x x from h 0 x)
  | succ n =>
    rw [head, last n (orient f x x) 1 0, orient_edge]
    have a := pos n 0
    have b := h (n+1) x
    rw [last] at b
    simp only [Nat.zero_add] at *
    simp [orient, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at *
    omega

def op (t : Nat) (f : Test) : Test := fun x y => run t (orient f x y)

theorem op_one (f : Test) : op 1 f = f := by
  funext x y
  simp [op, run, step, orient]

theorem op_line (t m : Nat) (f : Test) : line m (op t f) = op t (line m f) := by
  funext x y
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [head, ih]
    unfold op
    rw [← run_add]
    congr 1
    funext a b
    simp only [orient, head]
    split
    · simp
    · rw [show y+m+1+(b-1) = y+(b-1)+m+1 by omega,
          show x+1+(a-1) = x+(a-1)+1 by omega]

theorem op_dir (t : Nat) (f : Test) : dir (op t f) = op t (dir f) := by
  funext x y
  simp only [op, dir]
  congr 1
  funext a b
  unfold orient dir
  rw [show y+1+(b-1) = y+(b-1)+1 by omega]

theorem op_good (t : Nat) (f : Test) (h : Good f) (d : Good (dir f)) :
    Good (op t f) := by
  intro m x
  rw [op_line]
  cases t with
  | zero => simp [op, run, orient]
  | succ t =>
    apply run_pos
    apply orient_ready _ _ (lines_good m f h)
    intro n
    have e := lines_good m _ d n x
    rw [line_dir, line_dir] at e
    exact e


/-- Allow a defect only at an isolated shifted point. A positive-length
chain absorbs it, and the unshifted test is still nonnegative. -/
def Safe (f : Test) := 0 ≤ f 0 0 ∧ ∀ m, Good (line (m+1) f)

theorem op_safe (t : Nat) (f : Test) (h : Good f) (d : Safe (dir f)) :
    Safe (op t f) := by
  constructor
  · cases t with
    | zero => simp [op, run, orient]
    | succ t =>
      apply run_pos
      apply orient_ready _ _ h
      intro n
      cases n with
      | zero => exact d.1
      | succ n =>
        have e : 0 ≤ line (n+1) (dir f) 0 0 := d.2 n 0 0
        rw [line_dir] at e
        exact e
  · intro m
    rw [op_line]
    apply op_good _ _ (lines_good _ _ h)
    rw [← line_dir]
    exact d.2 m

theorem safe_of_pair (f : Test) (atZero : 0 ≤ f 0 0)
    (long : ∀ n x, 0 ≤ line (n+1) f x x)
    (paired : ∀ x, 0 ≤ line 2 f x x + f (x+1) (x+1)) : Safe f := by
  refine ⟨atZero, fun n => ?_⟩
  induction n with
  | zero =>
    intro m x
    match m with
    | 0 => exact long 0 x
    | 1 => rw [join 0 0]; exact paired _
    | m+2 =>
      rw [join (m+1) 0]
      exact Int.add_nonneg (long _ _) (long _ _)
  | succ n ih =>
    intro m x
    cases m with
    | zero => exact long _ _
    | succ m =>
      rw [join]
      exact Int.add_nonneg (long _ _) (ih _ _)

theorem three_op (a b c : Nat) (f : Test)
    (h : Good f) (h1 : Good (dir f)) (h2 : Good (dir (dir f)))
    (h3 : Safe (dir (dir (dir f)))) :
    0 ≤ op a (op b (op c f)) 0 0 := by
  have p := op_good c f h h1
  have q : Good (dir (op c f)) := by rw [op_dir]; exact op_good _ _ h1 h2
  have r : Safe (dir (dir (op c f))) := by
    rw [op_dir, op_dir]
    exact op_safe c _ h2 h3
  have s : Safe (dir (op b (op c f))) := by
    rw [op_dir]
    exact op_safe b _ q r
  exact (op_safe a _ (op_good b _ p q) s).1

#print axioms three_op


def sides (k : Nat) : Test := fun x y => test k (x+1) y + test k y (x+1)

theorem sides_line (k n x y : Nat) :
    line n (sides k) x y = line n (test k) (x+1) y + line n (test k) y (x+1) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [head, ih, head n (test k) (x+1), last n (test k) y]
    unfold sides
    omega

theorem evaluate (n k x y : Nat) :
    line n (test k) x y =
    (if x ≤ k+1 ∧ y ≤ k+1 ∧ x+y+n = k+1+(k+1) then (1:Int) else 0) -
    (if x ≤ k ∧ y ≤ k+2 ∧ x+y+n = k+(k+2) then (1:Int) else 0) := by
  have e (m a : Nat) : line m (test k) a y =
      line m (atom (k+1) (k+1)) a y - line m (atom k (k+2)) a y := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih =>
      rw [head, head m (atom _ _), head m (atom k _), ih]
      unfold test
      omega
  rw [e, on_line, on_line]

theorem sides_good (k : Nat) : Good (sides k) := by
  intro n x
  rw [sides_line, evaluate, evaluate]
  split <;> split <;> split <;> split <;> omega

theorem once_good (k : Nat) : Good (dir (sides k)) := by
  intro n x
  rw [line_dir]
  unfold dir
  rw [sides_line]
  exact Int.add_nonneg (test_good k n (x+1)) (test_good k n (x+1))

theorem twice_good (k : Nat) : Good (dir (dir (sides k))) := by
  intro n x
  rw [line_dir, line_dir]
  unfold dir
  rw [sides_line, evaluate, evaluate]
  split <;> split <;> split <;> split <;> omega

theorem three_safe (k : Nat) (hk : k+1 ≠ 2) : Safe (dir (dir (dir (sides k)))) := by
  apply safe_of_pair
  · simp [dir, sides, test, atom]
    grind
  · intro n x
    rw [line_dir, line_dir, line_dir]
    unfold dir
    rw [sides_line, evaluate, evaluate]
    split <;> split <;> split <;> split <;> omega
  · intro x
    rw [line_dir, line_dir, line_dir]
    unfold dir
    rw [sides_line, evaluate, evaluate]
    by_cases bal : k = x+2
    · subst k
      simp [sides, test, atom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have d : x+1+(x+1+1+1)+2 ≠ k+1+(k+1) := by omega
      have e : x+1+(x+1+1+1)+2 ≠ k+(k+2) := by omega
      have g : x+1+1+1+(x+1)+2 ≠ k+1+(k+1) := by omega
      have l : x+1+1+1+(x+1)+2 ≠ k+(k+2) := by omega
      simp only [d,e,g,l, and_false, if_false, sides, test, atom]
      split <;> split <;> split <;> split <;> omega

theorem sides_nonneg (a b c k : Nat) (hk : k+1 ≠ 2) :
    0 ≤ op a (op b (op c (sides k))) 0 0 :=
  three_op _ _ _ _ (sides_good k) (once_good k) (twice_good k) (three_safe k hk)

#print axioms sides_nonneg

end Paired.Band
