import Init

/- Standalone coefficient model. No dependency on the old proxy. -/
namespace Paired

abbrev Profile := Nat × Nat × Nat × Nat

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

structure Row where
  x : Nat
  y : Nat
  weight : Nat

def rows (t : Nat) : List Row :=
  (List.range (t+1)).flatMap fun a =>
    (List.range (a+1)).map fun s =>
      ⟨a, t-a+s, choose t a * choose a s⟩

def defect (xs : List Nat) : Option Nat :=
  let r := (xs.filter (· != 0)).length
  if r < 4 && xs.contains 1 then none else some (xs.sum - min r 3)

def classTotal (t : Nat) (f : Nat × Nat → Nat) : Nat :=
  ((rows t).map fun r => r.weight * f (r.x, r.y)).sum

def indicator (i j : Nat) (u v w z : Nat × Nat) : Nat :=
  if defect [u.1,v.1,w.1,z.1] == some i &&
     defect [u.2,v.2,w.2,z.2] == some j then 1 else 0

def block (t : Profile) (i j : Nat) : Nat :=
  let (a,b,c,d) := t
  classTotal a fun u => classTotal b fun v =>
    classTotal c fun w => classTotal d (indicator i j u v w)

def profiles (m : Profile) : List Profile :=
  let (a,b,c,d) := m
  (List.range (a+1)).flatMap fun i =>
    (List.range (b+1)).flatMap fun j =>
      (List.range (c+1)).flatMap fun k =>
        (List.range (d+1)).map fun l => (i,j,k,l)

def weight (m t : Profile) : Int :=
  let (a,b,c,d) := m
  let (i,j,k,l) := t
  ↑(choose a i * choose b j * choose c k * choose d l)

def weighted (m : Profile) (ts : List Profile) (f : Profile → Int) : Int :=
  (ts.map fun t => weight m t * f t).sum

theorem weighted_sub (m : Profile) (ts : List Profile) (f g : Profile → Int) :
    weighted m ts f - weighted m ts g = weighted m ts (fun t => f t - g t) := by
  induction ts with
  | nil => simp [weighted]
  | cons t ts ih =>
    simp only [weighted, List.map_cons, List.sum_cons, Int.mul_sub] at *
    omega

def coeff (m : Profile) (i j : Nat) : Int :=
  weighted m (profiles m) fun t => ↑(block t i j)

def localGap (t : Profile) (k : Nat) : Int :=
  (block t k k : Int) - block t (k-1) (k+1)

theorem gap_from_coefficients (m : Profile) (k : Nat) (h : Nat → Int)
    (pair : ∀ i j, h i * h j = coeff m i j) :
    h (k+1) * h (k+1) - h k * h (k+2) =
      weighted m (profiles m) (fun t => localGap t (k+1)) := by
  rw [pair, pair]
  exact weighted_sub m (profiles m) (fun t => ↑(block t (k+1) (k+1)))
    (fun t => ↑(block t k (k+2)))

#print axioms gap_from_coefficients
end Paired
