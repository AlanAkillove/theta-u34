import Shell
namespace Paired.Band

/-- The two distinguished rows and the remaining interior chains.
The parameter n in the first two constructors is the class size minus two. -/
inductive Packet where
  | low (n : Nat)
  | high (n : Nat)
  | inner (r : Core)

def packets (n : Nat) : List Packet :=
  .low n :: .high n :: (core n).map Packet.inner

/-- The two one-sided choices can be sent to either distinguished row.
The second coordinate is the actual occupancy, before the nullity shift. -/
def tips (n : Nat) (f : Key → Int) := f (0,n+2) + f (n+2,0)

def diagonal (u n : Nat) (f : Key → Int) := line n (fun x y => f (x,y)) u u

def Packet.read (later : Bool) (f : Key → Int) : Packet → Int
  | .low n => ((n:Int)+2)*diagonal 1 n f + if later then 0 else tips n f
  | .high n => ((n:Int)+2)*diagonal 1 (n+1) f + if later then tips n f else 0
  | .inner r => diagonal (r.base+2) r.width f

theorem read_all (n : Nat) (later : Bool) (f : Key → Int) :
    ((packets n).map (Packet.read later f)).sum = sumZ (n+2) f := by
  have e := shell n (fun x y => f (x,y))
  rw [run_eq, head, last n _ 1 0] at e
  simp only [packets, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def, Packet.read, diagonal, tips, mass, Core.eval, Nat.zero_add] at *
  rw [show 1+n+1=n+2 by omega] at e
  rw [e, show n+1+1=n+2 by omega]
  cases later <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    simp only [Int.add_mul, Int.one_mul] at * <;> omega

def Additive {A : Type} (L : (A → Int) → Int) :=
  (L (fun _ => 0) = 0) ∧ (∀ f g, L (fun a => f a + g a) = L f + L g)

theorem diag_add (n x y : Nat) (f g : Test) :
    line n (fun i j => f i j + g i j) x y = line n f x y + line n g x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [head, head n f, head n g, ih]
    omega

theorem Packet.linear (p : Packet) (l : Bool) : Additive (fun f => p.read l f) := by
  have zero (n x y : Nat) : line n (fun _ _ => 0) x y = 0 := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [head, ih]; rfl
  constructor
  · cases p <;> simp [Packet.read, tips, diagonal, zero]
  intro f g
  cases p <;> cases l <;> simp [Packet.read, tips, diagonal, diag_add, Int.mul_add] <;> omega

theorem distribute {A B : Type} {L : (A → Int) → Int} (h : Additive L)
    (xs : List B) (f : B → A → Int) :
    (xs.map fun b => L (f b)).sum = L (fun a => (xs.map fun b => f b a).sum) := by
  induction xs with
  | nil => exact h.1.symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, h.2, ih]

theorem sumZ_linear (n : Nat) : Additive (sumZ n) := by
  refine ⟨?_,sumZ_add n⟩
  simpa only [run_eq] using zero_run n

abbrev Quad (A : Type) := A × A × A × A
abbrev Mask := Quad Bool
abbrev Cells := Quad Packet
abbrev Obs := Key → Key → Key → Key → Int

def grid (a b c d : Nat) : List Cells :=
  (packets a).flatMap fun u => (packets b).flatMap fun v =>
    (packets c).flatMap fun w => (packets d).map fun z => (u,v,w,z)

def cell (s : Mask) (f : Obs) (p : Cells) : Int :=
  p.1.read s.1 fun u => p.2.1.read s.2.1 fun v =>
    p.2.2.1.read s.2.2.1 fun w => p.2.2.2.read s.2.2.2 (f u v w)

theorem sum_flat {A B : Type} (xs : List A) (g : A → List B) (f : B → Int) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.sum_append, ih]

#print axioms read_all


theorem commute_sum {A : Type} (p : Packet) (l : Bool)
    (xs : List A) (f : A → Key → Int) :
    (xs.map fun a => p.read l (f a)).sum =
      p.read l (fun x => (xs.map fun a => f a x).sum) :=
  distribute (p.linear l) xs f

theorem grid_eq (a b c d : Nat) (s : Mask) (f : Obs) :
    ((grid a b c d).map (cell s f)).sum = over (a+2) (b+2) (c+2) (d+2) f := by
  simp only [grid, sum_flat, List.map_map, Function.comp_def, cell, commute_sum, read_all, over]

#print axioms grid_eq

end Paired.Band
