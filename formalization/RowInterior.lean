import RowGrid
namespace Paired.Band

def Packet.width : Packet → Nat
  | .low n => n
  | .high n => n+1
  | .inner r => r.width

def Packet.shift : Packet → Nat
  | .inner r => r.base+1
  | _ => 0

def Packet.copies : Packet → Int
  | .low n | .high n => (n:Int)+2
  | .inner _ => 1

theorem Packet.pos (p : Packet) : 0 ≤ p.copies := by
  cases p <;> simp [copies] <;> omega

def consume (p : Packet) (f : Test) : Test := fun x y =>
  p.read false fun q => full f x y q.1 q.2

theorem consume_eq (p : Packet) (f : Test) (x y : Nat) :
    consume p f x y = p.copies * line p.width f (x+p.shift) (y+p.shift) := by
  have e (a n : Nat) :
      diagonal (a+1) n (fun q => full f x y q.1 q.2) =
        line n f (x+a) (y+a) := full_line f x y a a n
  cases p with
  | low n =>
    unfold consume
    rw [Packet.read, e 0]
    simp [Packet.copies,Packet.width,Packet.shift,tips,full]
  | high n =>
    unfold consume
    rw [Packet.read, e 0]
    simp [Packet.copies,Packet.width,Packet.shift]
  | inner r =>
    unfold consume
    rw [Packet.read, e (r.base+1)]
    simp [Packet.copies,Packet.width,Packet.shift]

theorem read_push (P : Prop) [Decidable P] (p : Packet) (b : Bool) (f : Key → Int) :
    (if P then 0 else p.read b f) = p.read b (fun q => if P then 0 else f q) := by
  by_cases h : P
  · simp only [if_pos h]; exact (p.linear b).1.symm
  · simp [h]

theorem line_scale (n x y : Nat) (a : Int) (f : Test) :
    line n (fun i j => a * f i j) x y = a * line n f x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [head, ih, head, Int.mul_add]

theorem read_scale (p : Packet) (l : Bool) (a : Int) (f : Key → Int) :
    p.read l (fun q => a * f q) = a * p.read l f := by
  cases p <;> cases l <;> simp [Packet.read,diagonal,tips,line_scale,Int.mul_add,
    Int.mul_left_comm]

theorem consume_good (p : Packet) (f : Test) (h : Good f) : Good (consume p f) := by
  intro m x
  have eq (n a b : Nat) : line n (consume p f) a b =
      p.copies * line n (line p.width f) (a+p.shift) (b+p.shift) := by
    induction n generalizing a with
    | zero => exact consume_eq _ _ _ _
    | succ n ih =>
      rw [head, consume_eq, ih, head, Int.mul_add]
      rw [show b+n+1+p.shift=b+p.shift+n+1 by omega,
        show a+1+p.shift=a+p.shift+1 by omega]
  rw [eq]
  exact Int.mul_nonneg p.pos (lines_good _ _ h _ _)

theorem inside_cell (k : Nat) (p : Cells) :
    assigned .inside k p = 12 * consume p.1 (consume p.2.1 (consume p.2.2.1
      (consume p.2.2.2 (test k)))) 1 1 := by
  have e (u v w : Key) : charge .inside k basic u v w = fun z => 12 * bothFull [u.1,v.1,w.1,z.1] [u.2,v.2,w.2,z.2] k := by
    funext z
    simp [charge,sample,basic,inside_indicator]
  simp only [assigned,tickets,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,cell,e,read_scale]
  unfold basic
  unfold consume full
  simp only [read_push]
  congr 1
  apply congrArg (p.1.read false)
  funext u
  apply congrArg (p.2.1.read false)
  funext v
  apply congrArg (p.2.2.1.read false)
  funext w
  apply congrArg (p.2.2.2.read false)
  funext z
  simp only [bothFull, List.mem_cons,List.not_mem_nil,or_false,excess,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
  have combine (P Q : Prop) [Decidable P] [Decidable Q] (v : Int) :
      (if P then 0 else if Q then 0 else v) = if P ∨ Q then 0 else v := by
    by_cases h : P <;> simp [h]
  simp only [combine]
  congr 1
  apply propext
  grind

theorem cell_pos (k : Nat) (p : Cells) : 0 ≤ assigned .inside k p := by
  rw [inside_cell]
  exact Int.mul_nonneg (by decide) (consume_good _ _ (consume_good _ _
    (consume_good _ _ (consume_good _ _ (test_good k)))) 0 1)

theorem row_pos (xs : List Cells) (k : Nat) (r : Profile) : 0 ≤ (row xs k r).inside := by
  simp only [row,subtotal]
  generalize List.filter _ xs = ys
  induction ys with
  | nil => exact Int.le_refl _
  | cons p ys ih => exact Int.add_nonneg (cell_pos k p) ih

#print axioms inside_cell
#print axioms row_pos

end Paired.Band
