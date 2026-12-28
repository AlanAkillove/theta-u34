import Closure
namespace Paired.Band

theorem op_comm (a b : Nat) (f : Test) : op a (op b f) = op b (op a f) := by
  funext x y
  have push (l : List (List Part)) (P : Prop) [Decidable P] (g : List Part → Int) :
      (if P then (0:Int) else (l.map g).sum) = (l.map fun t => if P then 0 else g t).sum := by
    by_cases h : P <;> simp [h,sum_zero_map]
  simp only [op,orient,run_eq,sumZ,push]
  rw [swap_sum]
  repeat (apply congrArg List.sum; apply List.map_congr_left; intro _ _)
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  grind

theorem run_above (t : Nat) (f : Test) (h : ∀ x y, t≤x+y → f x y=0) : run t f=0 := by
  induction t generalizing f with
  | zero => exact h 0 0 (by decide)
  | succ n ih =>
    rw [run]
    apply ih
    intro x y e
    rw [step,h _ _ (by omega),h _ _ (by omega),h _ _ (by omega)]
    rfl

theorem third_line (n : Nat) :
    line (n+1) (dir (dir (dir (sides 1)))) = fun _ _ => 0 := by
  have z (x y : Nat) (h : 0<x+y) : dir (dir (dir (sides 1))) x y=0 := by
    simp [dir,sides,test,atom]
    grind
  funext x y
  have aux (m a : Nat) (pos : 0<a) : line m (dir (dir (dir (sides 1)))) a y = 0 := by
    induction m generalizing a with
    | zero => exact z _ _ (by omega)
    | succ m ih => rw [head,z _ _ (by omega),ih _ (by omega),Int.add_zero]
  rw [head,z _ _ (by omega),aux _ _ (by omega),Int.add_zero]

theorem twice_clean (t : Nat) (ne : t≠3) : Good (dir (dir (op t (sides 1)))) := by
  rw [op_dir,op_dir]
  intro m x
  cases m with
  | succ n =>
    rw [op_line]
    have g : Good (dir (line (n+1) (dir (dir (sides 1))))) := by
      rw [← line_dir,third_line]
      intro m y
      have e (a : Nat) : line m (fun _ _ => 0) a y = 0 := by
        induction m generalizing a with
        | zero => rfl
        | succ m ih => rw [head,ih,Int.zero_add]
      rw [e]; exact Int.le_refl _
    exact op_good t _ (lines_good _ _ (twice_good 1)) g 0 x
  | zero =>
    change 0 ≤ run t (orient (dir (dir (sides 1))) x x)
    match t with
    | 0 => simp [run,orient]
    | 1 =>
      change 0 ≤ op 1 (dir (dir (sides 1))) x x
      rw [op_one]; exact twice_good 1 0 x
    | 2 =>
      rw [run,run,run]
      by_cases h : x=0
      · subst x; decide
      simp [step,orient,dir,sides,test,atom]
      grind
    | 3 => contradiction
    | n+4 =>
      rw [run_above]
      · exact Int.le_refl _
      intro a b h
      unfold orient
      split
      · rfl
      simp [dir,sides,test,atom]
      grind


theorem three_positive (a b c : Nat) (h : ¬(a=3 ∧ b=3 ∧ c=3)) :
    0 ≤ op a (op b (op c (sides 1))) 0 0 := by
  have last (u v w : Nat) (ne : w≠3) : 0 ≤ op u (op v (op w (sides 1))) 0 0 := by
    have g := op_good w _ (sides_good 1) (once_good 1)
    have j : Good (dir (op w (sides 1))) := by
      rw [op_dir]
      exact op_good w _ (once_good 1) (twice_good 1)
    have m : Good (dir (op v (op w (sides 1)))) := by
      rw [op_dir]
      exact op_good v _ j (twice_clean w ne)
    exact op_good u _ (op_good v _ g j) m 0 0
  by_cases hc : c=3
  · by_cases hb : b=3
    · rw [op_comm a b,op_comm a c]
      exact last _ _ _ (by grind)
    · rw [op_comm b c]; exact last _ _ _ hb
  · exact last _ _ _ hc

def bounded (f : Test) (n : Nat) := ∀ x y, n < x+y → f x y=0

theorem cut_three (f : Test) (n : Nat) (h : bounded f (n+1)) :
    bounded (op 3 f) n ∧ ∀ x y, n=x+y → op 3 f x y=3*f x (y+1) := by
  constructor
  · intro x y e
    apply run_above
    intro a b m
    unfold orient
    split
    · rfl
    · apply h; omega
  · intro x y e
    simp [op,run,step,orient]
    have m (u v : Nat) (hu : 2≤u+v) : f (x+u) (y+v) = 0 := h _ _ (by omega)
    have q (v : Nat) (hv : 2≤v) : f x (y+v)=0 := h _ _ (by omega)
    have r : f (x+2) y=0 := h _ _ (by omega)
    rw [r,m 1 1 (by decide),m 2 1 (by decide),m 1 2 (by decide),m 2 2 (by decide),q 2 (by decide)]
    omega

theorem meet_cut (f : Test) (n : Nat) (h : bounded f (n+1)) : bounded (meet 3 f) n := by
  intro x y e
  apply run_above
  intro a b m
  unfold full
  split
  · rfl
  · apply h; omega

theorem defect_value : op 3 (op 3 (op 3 (sides 1))) 0 0 = -27 := by
  have z : bounded (sides 1) 3 := by
    intro x y g
    simp [sides,test,atom]
    grind
  obtain ⟨a,b⟩ := cut_three _ 2 z
  obtain ⟨c,d⟩ := cut_three _ 1 a
  obtain ⟨_,e⟩ := cut_three _ 0 c
  rw [e 0 0 rfl,d 0 1 rfl,b 0 2 rfl]
  rfl

#print axioms twice_clean
#print axioms three_positive
#print axioms defect_value
end Paired.Band
