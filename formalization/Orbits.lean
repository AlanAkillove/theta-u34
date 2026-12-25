import CentreTest
import RowSupport
namespace Paired.Band

theorem reverse_line (n : Nat) (f : Test) (a b : Nat) :
    line n (fun i j => f j i) a b = line n f b a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [head, ih, last, Int.add_comm]

theorem read_flip (p : Packet) (s : Bool) (f : Key → Int) :
    p.read s (fun q => f (q.2,q.1)) = p.read s f := by
  have d (a n : Nat) : diagonal a n (fun q => f (q.2,q.1)) = diagonal a n f :=
    reverse_line n (fun i j => f (i,j)) a a
  have e (n : Nat) : tips n (fun q => f (q.2,q.1)) = tips n f := Int.add_comm _ _
  cases p <;> simp only [Packet.read,d,e]

def reverseObs (f : Obs) : Obs := fun u v w z =>
  f (u.2,u.1) (v.2,v.1) (w.2,w.1) (z.2,z.1)

theorem cell_flip (p : Cells) (s : Mask) (f : Obs) :
    cell s (reverseObs f) p = cell s f p := by
  unfold cell reverseObs
  rw [← read_flip p.1 s.1]
  apply congrArg (p.1.read s.1)
  funext u
  rw [← read_flip p.2.1 s.2.1]
  apply congrArg (p.2.1.read s.2.1)
  funext v
  rw [← read_flip p.2.2.1 s.2.2.1]
  apply congrArg (p.2.2.1.read s.2.2.1)
  funext w
  exact read_flip _ _ _

theorem read_add (p : Packet) (s : Bool) (f g : Key → Int) :
    p.read s (fun q => f q + g q) = p.read s f + p.read s g := (p.linear s).2 f g

theorem cell_add (p : Cells) (s : Mask) (f g : Obs) :
    cell s (fun u v w z => f u v w z + g u v w z) p = cell s f p + cell s g p := by
  unfold cell
  simp only [read_add]

def xs4 (u v w z : Key) := [u.1,v.1,w.1,z.1]
def ys4 (u v w z : Key) := [u.2,v.2,w.2,z.2]

def directed (f : Test) : Obs := fun u v w z =>
  if 0 ∈ ys4 u v w z then leftSide f (xs4 u v w z) (ys4 u v w z) else 0

theorem mixed_split (k : Nat) (u v w z : Key) :
    sample .mixed k u v w z = directed (first k) u v w z +
    reverseObs (directed (second k)) u v w z := by
  let x := xs4 u v w z
  let y := ys4 u v w z
  have eq : phase u v w z = .mixed ↔ (0 ∉ x ∧ 0 ∈ y) ∨ (0 ∈ x ∧ 0 ∉ y) := by
    change (if x.contains 0 && y.contains 0 then Phase.boundary else
      if x.contains 0 || y.contains 0 then .mixed else .inside) = .mixed ↔ _
    simp only [Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem]
    grind
  change _ = (if 0 ∈ y then leftSide (first k) x y else 0) +
    (if 0 ∈ x then leftSide (second k) y x else 0)
  unfold sample part
  split
  next h =>
    rw [indicator_mul, indicator_mul]
    change ((hit (k+1) x * hit (k+1) y : Nat) : Int) - ((hit k x * hit (k+2) y : Nat) : Int) = _
    rcases eq.mp h with ⟨a,b⟩ | ⟨a,b⟩
    · rw [full_hit x rfl a,full_hit x rfl a,missing_hit y rfl b,missing_hit y rfl b]
      by_cases single : 1 ∈ y
      · simp [a,b,leftSide,single]
      simp only [a,b,leftSide,single,false_or,if_true,if_false,Int.add_zero,
        pair_eval,first,Nat.add_comm 1 (excess x)]
    · rw [missing_hit x rfl a,missing_hit x rfl a,full_hit y rfl b,full_hit y rfl b]
      by_cases single : 1 ∈ x
      · simp [a,b,leftSide,single]
      simp only [a,b,leftSide,single,false_or,if_true,if_false,Int.zero_add,
        pair_eval,second,Nat.add_comm 1 (excess y)]
  next h =>
    by_cases a : 0 ∈ x
    · have b : 0 ∈ y := by grind
      simp [a,b,leftSide]
    · have b : 0 ∉ y := by grind
      simp [a,b]

def selected (i : Nat) (f : Test) : Obs := fun u v w z =>
  if firstMiss (u,v,w,z) = i then directed f u v w z else 0

theorem miss_flip (u v w z : Key) :
    firstMiss ((u.2,u.1),(v.2,v.1),(w.2,w.1),(z.2,z.1)) = firstMiss (u,v,w,z) := by
  unfold firstMiss
  have e : (fun i => absentX ((u.2,u.1),(v.2,v.1),(w.2,w.1),(z.2,z.1)) i ||
      absentY ((u.2,u.1),(v.2,v.1),(w.2,w.1),(z.2,z.1)) i) =
      (fun i => absentX (u,v,w,z) i || absentY (u,v,w,z) i) := by
    funext i
    match i with
    | 0 | 1 | 2 | _+3 => simp [absentX,absentY,entry,Bool.or_comm]
  rw [e]

theorem single_cell (p : Cells) (i k : Nat) :
    cell (single i).mask (charge .mixed k (single i)) p =
    12 * cell (single i).mask (selected i (sides k)) p := by
  have e : charge .mixed k (single i) = fun u v w z => 12 *
      (selected i (first k) u v w z + reverseObs (selected i (second k)) u v w z) := by
    funext u v w z
    simp only [charge,mixed_split,selected,reverseObs,miss_flip,single]
    split <;> simp
  have g : selected i (sides k) = fun u v w z =>
      selected i (first k) u v w z + selected i (second k) u v w z := by
    funext u v w z
    unfold selected directed leftSide
    split
    · split
      · split <;> rfl
      · rfl
    · rfl
  rw [e,g]
  have sc (f : Obs) (s : Mask) :
      cell s (fun u v w z => 12 * f u v w z) p = 12 * cell s f p := by
    unfold cell
    simp only [read_scale]
  rw [sc,cell_add,cell_flip,cell_add]

#print axioms single_cell

end Paired.Band
