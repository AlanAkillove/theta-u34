import SupportSplit
namespace Paired.Band

abbrev Test := Nat → Nat → Int

/-- Evaluate a test on the translates of the chain C_n. -/
def line : Nat → Test → Test
  | 0, f => f
  | n+1, f => fun x y => f x (y+n+1) + line n f (x+1) y

def Good (f : Test) := ∀ n x, 0 ≤ line n f x x

theorem head (n : Nat) (f : Test) (x y : Nat) :
    line (n+1) f x y = f x (y+n+1) + line n f (x+1) y := rfl

theorem last (n : Nat) (f : Test) (x y : Nat) :
    line (n+1) f x y = line n f x (y+1) + f (x+n+1) y := by
  induction n generalizing x with
  | zero => simp [line]
  | succ n ih =>
    rw [head, ih, head, Int.add_assoc]
    rw [show y+1+n+1 = y+(n+1)+1 by omega, show x+1+n+1 = x+(n+1)+1 by omega]

theorem join (m n : Nat) (f : Test) (x y : Nat) :
    line (m+1) (line (n+1) f) x y =
    line (m+n+2) f x y + line m (line n f) (x+1) (y+1) := by
  induction m generalizing x with
  | zero =>
    change line (n+1) f x (y+1) + line (n+1) f (x+1) y =
      line (0+n+2) f x y + line n f (x+1) (y+1)
    rw [Nat.zero_add, head (n+1), head n f x (y+1)]
    rw [show y+1+n+1 = y+(n+1)+1 by omega]
    omega
  | succ m ih =>
    rw [head, ih, head m (line n f), head (m+1+n+1), head n f x]
    rw [show y+(m+1)+1+n+1 = y+(m+1+n+1)+1 by omega,
        show y+1+m+1 = y+(m+1)+1 by omega,
        show m+1+n+1 = m+n+2 by omega]
    omega

theorem lines_good (n : Nat) (f : Test) (h : Good f) : Good (line n f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro m x
    cases m with
    | zero => exact h _ _
    | succ m =>
      rw [join]
      exact Int.add_nonneg (h _ _) (ih _ _)

def step (f : Test) : Test := fun x y => f (x+1) y + (f x (y+1) + f (x+1) (y+1))

theorem step_line (n : Nat) (f : Test) (x y : Nat) :
    line (n+1) (step f) x y =
    line (n+2) f x y + line n f (x+1) (y+1) + line (n+1) f (x+1) (y+1) := by
  have aux (m x y : Nat) :
      line m (step f) x y = line m f (x+1) y + (line m f x (y+1) + line m f (x+1) (y+1)) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      simp only [line, step] at *
      rw [ih, show y+m+1+1 = y+1+m+1 by omega]
      omega
  rw [aux, head (n+1), head n f x (y+1)]
  rw [show y+1+n+1 = y+(n+1)+1 by omega]
  omega
def Ready (f : Test) : Prop :=
  (∀ n u, 0 ≤ line n f (u+1) (u+1)) ∧
  (∀ n, 0 ≤ line (n+1) f 0 0 + line n f 1 1)

theorem ready_step (f : Test) (h : Ready f) : Ready (step f) := by
  have pos (n u : Nat) : 0 ≤ line n (step f) (u+1) (u+1) := by
    cases n with
    | zero =>
      have h1 := h.1 1 u
      have h0 := h.1 0 (u+1)
      simp only [line, step, Nat.add_zero] at *
      omega
    | succ n =>
      rw [step_line]
      exact Int.add_nonneg (Int.add_nonneg (h.1 _ _) (h.1 _ _)) (h.1 _ _)
  refine ⟨pos, fun n => ?_⟩
  rw [step_line]
  have a := h.2 (n+1)
  change 0 ≤ line (n+2) f 0 0 + line (n+1) f 1 1 at a
  have b := h.1 n 0
  have c := pos n 0
  simp only [Nat.zero_add] at *
  omega

def run : Nat → Test → Int
  | 0, f => f 0 0
  | n+1, f => run n (step f)

theorem run_pos (n : Nat) (f : Test) (h : Ready f) : 0 ≤ run (n+1) f := by
  induction n generalizing f with
  | zero =>
    have a := h.2 0
    simp [run, step, line] at *
    omega
  | succ n ih => exact ih _ (ready_step f h)

def gate (f : Test) (x y : Nat) : Test := fun a b =>
  if a = 1 ∨ b = 1 then 0 else f (x+(a-1)) (y+(b-1))

theorem trimmed (f : Test) (x y u n : Nat) :
    line n (gate f x y) (u+2) (u+2) =
    line n f (x+(u+1)) (y+(u+1)) := by
  have aux (a b m : Nat) : line m (gate f x y) (a+2) (b+2) =
      line m f (x+(a+1)) (y+(b+1)) := by
    induction m generalizing a with
    | zero => simp [line, gate]
    | succ m ih =>
      rw [head, head, ih (a+1)]
      simp [gate, Nat.add_comm, Nat.add_left_comm]
      omega
  exact aux _ _ _

theorem strip (f : Test) (x y n : Nat) :
    line (n+2) (gate f x y) 1 1 = line n (gate f x y) 2 2 := by
  rw [head, last]
  simp [gate]

theorem gate_ready (f : Test) (x : Nat) (h : Good f) : Ready (gate f x x) := by
  have pos (n u : Nat) : 0 ≤ line n (gate f x x) (u+1) (u+1) := by
    match u, n with
    | 0, 0 | 0, 1 => simp [line, gate]
    | 0, n+2 => rw [strip, trimmed f x x 0]; exact h _ _
    | u+1, n => rw [trimmed]; exact h _ _
  refine ⟨pos, fun n => ?_⟩
  cases n with
  | zero => simp [line, gate]
  | succ n =>
    rw [head, last n (gate f x x) 1 0]
    have a := pos n 0
    have b := h (n+1) x
    rw [head] at b
    cases n with
    | zero => simp [line, gate] at *; omega
    | succ n =>
      rw [strip, trimmed f x x 0]
      rw [last n f (x+1) x] at b
      simp only [Nat.zero_add] at *
      have e : 1+(n+1) = n+2 := by omega
      simp [gate, e, Nat.add_assoc] at *
      omega
theorem run_add (n : Nat) (f g : Test) :
    run n (fun x y => f x y + g x y) = run n f + run n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have e : step (fun x y => f x y + g x y) = fun a b => step f a b + step g a b := by
      funext a b
      simp only [step]
      omega
    rw [run, e, ih]; rfl

def applyClass (t : Nat) (f : Test) : Test := fun x y => run t (gate f x y)

theorem apply_line (t m : Nat) (f : Test) (x y : Nat) :
    line m (applyClass t f) x y = applyClass t (line m f) x y := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [head, ih]
    unfold applyClass
    rw [← run_add]
    congr 1
    funext a b
    simp only [gate, head]
    split
    · simp
    · rw [show y+m+1+(b-1) = y+(b-1)+m+1 by omega,
          show x+1+(a-1) = x+(a-1)+1 by omega]

theorem apply_good (t : Nat) (f : Test) (h : Good f) : Good (applyClass t f) := by
  intro m x
  rw [apply_line]
  have b := lines_good m f h
  cases t with
  | zero => simpa [applyClass, run, gate] using (show 0 ≤ line m f x x from h m x)
  | succ t => exact run_pos t _ (gate_ready _ x b)

/-- Point masses on the centre minus its left neighbour. -/
def atom (i j : Nat) : Test := fun x y => if x = i ∧ y = j then 1 else 0
def test (k : Nat) : Test := fun x y => atom (k+1) (k+1) x y - atom k (k+2) x y

theorem on_line (n i j x y : Nat) :
    line n (atom i j) x y =
      if x ≤ i ∧ y ≤ j ∧ x+y+n = i+j then 1 else 0 := by
  induction n generalizing x with
  | zero => simp only [line, atom]; split <;> split <;> omega
  | succ n ih =>
    rw [head, ih]
    unfold atom
    split <;> split <;> split <;> omega

theorem test_good (k : Nat) : Good (test k) := by
  have e (m x y : Nat) : line m (test k) x y =
      line m (atom (k+1) (k+1)) x y - line m (atom k (k+2)) x y := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [head, head m (atom _ _), head m (atom k _), ih]
      unfold test
      omega
  intro n x
  rw [e, on_line, on_line]
  split <;> split <;> omega

theorem run_labelled (t : Nat) (f g : Key → Nat) :
    run t (fun a b => (f (a,b) : Int) - g (a,b)) =
    (labelled t f : Int) - labelled t g := by
  induction t generalizing f g with
  | zero => simp [run, labelled, total, words, label, nx, ny]
  | succ t ih =>
    let diff (p q : Key → Nat) : Test := fun a b => (p (a,b) : Int) - q (a,b)
    have eq : step (diff f g) = fun a b =>
        diff (leftF f) (leftF g) a b +
        (diff (rightF f) (rightF g) a b + diff (bothF f) (bothF g) a b) := by
      funext a b
      simp only [step, diff, leftF, rightF, bothF]
    change run (t+1) (diff f g) = _
    rw [run, eq, run_add, run_add, labelled_succ, labelled_succ t g]
    unfold diff
    rw [ih, ih, ih]
    omega

#print axioms apply_good
#print axioms test_good
#print axioms run_labelled
end Paired.Band
