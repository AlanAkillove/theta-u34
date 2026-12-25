import MixedOne
namespace Paired.Band

/-- An occupancy chain whose two ends already have at least two labels
on each side. The actual common shift is base+2. -/
structure Core where
  base : Nat
  width : Nat

def Core.eval (r : Core) (f : Test) :=
  line r.width f (r.base+2) (r.base+2)

def Core.grow (r : Core) : List Core :=
  ⟨r.base,r.width+1⟩ :: ⟨r.base+1,r.width⟩ ::
  match r.width with
  | 0 => []
  | n+1 => [⟨r.base+1,n⟩]

def mass (rs : List Core) (f : Test) := (rs.map fun r => r.eval f).sum

theorem mass_append (rs ss : List Core) (f : Test) :
    mass (rs ++ ss) f = mass rs f + mass ss f := by
  simp [mass, List.sum_append]

theorem mass_cons (r : Core) (rs : List Core) (f : Test) :
    mass (r::rs) f = r.eval f + mass rs f := rfl

theorem mass_copies (n : Nat) (r : Core) (f : Test) :
    mass (List.replicate n r) f = (n:Int)*r.eval f := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.replicate_succ, mass_cons, ih]
    simp [Int.add_mul, Int.add_comm]

theorem grow_eval (r : Core) (f : Test) : r.eval (step f) = mass r.grow f := by
  rcases r with ⟨b, _|n⟩
  · simp [Core.grow, mass, Core.eval, line, step, Nat.add_assoc]
    omega
  · simp only [Core.eval, step_line, Core.grow, mass, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_assoc, Nat.reduceAdd]
    omega

theorem mass_step (rs : List Core) (f : Test) :
    mass rs (step f) = mass (rs.flatMap Core.grow) f := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [mass_cons, List.flatMap_cons, mass_append, ih, grow_eval]

/-- Descendants of the two chains at height one which enter the core. -/
def spill (n : Nat) : List Core :=
  ⟨0,n⟩ :: match n with
  | 0 => []
  | m+1 => [⟨0,m⟩]

theorem at_one (n : Nat) (f : Test) :
    line n (step f) 1 1 = line (n+1) f 1 1 + mass (spill n) f := by
  cases n with
  | zero => simp [line, step, mass, spill, Core.eval]; omega
  | succ n =>
    rw [step_line]
    simp only [spill, mass, Core.eval, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
    omega

def core : Nat → List Core
  | 0 => [⟨0,0⟩]
  | n+1 =>
    (core n).flatMap Core.grow ++
    (List.replicate (n+1) (spill n)).flatten ++
    (List.replicate (n+2) (spill (n+1))).flatten

theorem mass_repeat (n : Nat) (rs : List Core) (f : Test) :
    mass (List.replicate n rs).flatten f = (n:Int)*mass rs f := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, mass_append, ih]
    simp [Int.add_mul, Int.add_comm]

/-- At height zero only the outer chain survives. At height one the
two multiplicities grow by exactly one at each new label. -/
theorem shell (n : Nat) (f : Test) :
    run (n+2) f = line (n+2) f 0 0 +
      ((n:Int)+1) * line n f 1 1 + ((n:Int)+2) * line (n+1) f 1 1 +
      mass (core n) f := by
  induction n generalizing f with
  | zero =>
    simp [run, step, line, mass, core, Core.eval]
    omega
  | succ n ih =>
    rw [run, ih, step_line, at_one, at_one, mass_step, core,
      mass_append, mass_append, mass_repeat, mass_repeat]
    simp only [Int.natCast_add, Int.natCast_one, Nat.reduceAdd, Int.mul_add,
      Int.add_mul, Int.one_mul, Nat.zero_add, Nat.add_assoc]
    omega
#print axioms shell

end Paired.Band
