import Relabel
namespace Paired.Band

def tipAt (p : Packet) (l : Bool) : Option Nat :=
  match p with
  | .low n => if l then none else some n
  | .high n => if l then some n else none
  | .inner _ => none

theorem tip_read (p : Packet) (l : Bool) (g : Key → Int)
    (h : ∀ a b, 0<a → 0<b → g (a,b) = 0) :
    p.read l g = match tipAt p l with
      | some n => tips n g
      | none => 0 := by
  have e (n x : Nat) (hx : 0<x) : diagonal x n g = 0 :=
    diag_zero n x x g (by intro a b ha hb; exact h a b (by omega) (by omega))
  cases p with
  | low n => rw [Packet.read,e n 1 (by decide)]; cases l <;> simp [tipAt]
  | high n => rw [Packet.read,e (n+1) 1 (by decide)]; cases l <;> simp [tipAt]
  | inner r => rw [Packet.read,e _ _ (by omega)]; rfl

theorem none_read (p : Packet) (l : Bool) :
    p.read l (fun _ => 0) = 0 := (p.linear l).1

theorem pair_tips (k : Nat) (l : Bool) (a b c d : Packet) :
    onePair k l a b c d =
      match tipAt a l, tipAt b l with
      | some i,some j => c.read (!l) fun w =>
          d.read (!l) (pairObs l (test k) (0,i+2) (j+2,0) w)
      | _,_ => 0 := by
  unfold onePair
  rw [cell_congr _ _ _ (pairObs l (test k)) (fun u v w z hu hv hw hz =>
    focus_pair _ _ _ _ hu hv hw hz _ _)]
  unfold cell
  rw [tip_read]
  · cases h : tipAt a l with
    | none => rfl
    | some i =>
      unfold tips
      dsimp only
      have no (x : Nat) : b.read l (fun v => c.read (!l) (fun w =>
          d.read (!l) (pairObs l (test k) (x+2,0) v w))) = 0 := by
        unfold pairObs
        simp only [Nat.succ_ne_zero,false_and,if_false,none_read]
      rw [no,Int.add_zero,tip_read]
      · cases hb : tipAt b l with
        | none => rfl
        | some j =>
          unfold tips
          dsimp only
          have no' : c.read (!l) (fun w => d.read (!l) (pairObs l (test k) (0,i+2) (0,j+2) w)) = 0 := by
            unfold pairObs
            simp only [Nat.succ_ne_zero,and_false,if_false,none_read]
          rw [no',Int.zero_add]
      · intro x y _ hy
        unfold pairObs
        simp only [show y≠0 by omega,and_false,if_false,none_read]
  · intro x y hx _
    unfold pairObs
    simp only [show x≠0 by omega,false_and,if_false,none_read]

def mirror (k : Nat) : Test := fun x y => test k x y + test k y x

def factor (p : Packet) (f : Test) : Test := fun x y =>
  p.read true fun q => halves q * gate f x y q.1 q.2

theorem factor_form (i j k : Nat) (p q : Packet) :
    p.read true (fun w => q.read true (pairObs false (test k) (0,i+2) (j+2,0) w)) =
    3 * factor p (factor q (test k)) (j+1) (i+1) := by
  unfold factor gate
  simp only [read_push,← read_scale]
  apply congrArg (p.read true)
  funext w
  apply congrArg (q.read true)
  funext z
  simp only [pairObs,xs4,ys4,excess,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.mem_cons,List.not_mem_nil,or_false, Bool.false_eq_true,if_false,
    Nat.add_zero,Int.mul_assoc]
  simp [Nat.add_assoc,eq_comm]
  split <;> simp_all <;> grind

end Paired.Band
