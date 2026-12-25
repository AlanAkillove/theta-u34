import Product

namespace Paired

inductive Phase where
  | inside | mixed | boundary
  deriving DecidableEq

def phase (u v w z : Key) : Phase :=
  let x := [u.1,v.1,w.1,z.1].contains 0
  let y := [u.2,v.2,w.2,z.2].contains 0
  if x && y then .boundary else if x || y then .mixed else .inside

def part (p : Phase) (i j : Nat) (u v w z : Key) : Nat :=
  if phase u v w z = p then indicator i j u v w z else 0

theorem split_indicator (i j : Nat) (u v w z : Key) :
    indicator i j u v w z =
    part .inside i j u v w z + part .mixed i j u v w z + part .boundary i j u v w z := by
  unfold part
  cases phase u v w z <;> simp

def phaseCount (p : Phase) (t : Profile) (i j : Nat) :=
  let (a,b,c,d) := t
  labelled a fun u => labelled b fun v =>
    labelled c fun w => labelled d (part p i j u v w)

theorem split_block (t : Profile) (i j : Nat) :
    block t i j =
      phaseCount .inside t i j + phaseCount .mixed t i j + phaseCount .boundary t i j := by
  rw [block_eq_labelled]
  rcases t with ⟨a,b,c,d⟩
  have fn : indicator i j = fun u v w z =>
      part .inside i j u v w z + part .mixed i j u v w z + part .boundary i j u v w z :=
    funext fun u => funext fun v => funext fun w => funext (split_indicator i j u v w)
  simp only [labelledBlock, phaseCount, fn, labelled_add]

def phaseGap (p : Phase) (t : Profile) (k : Nat) : Int :=
  (phaseCount p t k k : Int) - phaseCount p t (k-1) (k+1)

theorem split_local (t : Profile) (k : Nat) :
    localGap t k = phaseGap .inside t k + phaseGap .mixed t k + phaseGap .boundary t k := by
  unfold localGap phaseGap
  rw [split_block, split_block]
  omega

#print axioms split_block
#print axioms split_local
end Paired
