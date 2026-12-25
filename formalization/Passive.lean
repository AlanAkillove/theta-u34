import Pointed
namespace Paired.Band

theorem point_line (p : Packet) (i j n : Nat) (f : Test) :
    line n (point p i j f) = point p i j (line n f) := by
  funext x y
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [head, ih]
    unfold point
    rw [← read_add]
    congr 1
    funext q
    rw [head]
    split
    · rw [show y+n+1+(q.2-1)=y+(q.2-1)+n+1 by omega,
          show x+1+(q.1-1)=x+(q.1-1)+1 by omega]
    · rfl

theorem point_trans (p : Packet) (i j s t : Nat) (f : Test) (x y : Nat) :
    point p i j (fun a b => f (a+s) (b+t)) x y = point p i j f (x+s) (y+t) := by
  unfold point
  congr 1
  funext q
  dsimp only
  rw [show x+(q.1-1)+s=x+s+(q.1-1) by omega,
    show y+(q.2-1)+t=y+t+(q.2-1) by omega]

instance (p : Packet) : Decidable (pure p) := by cases p <;> simp [pure] <;> infer_instance

theorem marked (p : Packet) (i : Nat) (f : Test) (x y : Nat) :
    point p i i f x y = if pure p then 0 else f (x+p.width+1) y := by
  have e (n a : Nat) (pos : 0<a) :
      diagonal a n (fun q => if pass i i q then f (x+(q.1-1)) (y+(q.2-1)) else 0) = 0 := by
    apply diag_zero n a a (fun q => if pass i i q then f (x+(q.1-1)) (y+(q.2-1)) else 0)
    intro b c hb hc
    simp [pass, show c ≠ 0 by omega]
  cases p with
  | low n =>
    unfold point
    rw [Packet.read, e n 1 (by decide)]
    simp [pure, tips, pass, Packet.width, Nat.add_assoc]
  | high n =>
    unfold point
    rw [Packet.read, e (n+1) 1 (by decide)]
    simp [pure]
  | inner r =>
    unfold point
    rw [Packet.read,e _ _ (by omega)]
    simp [pure]

theorem passive_edge (i j n x y : Nat) (ne : i ≠ j) (f : Test) :
    diagonal 1 (n+1) (fun q => if pass i j q then
      f (x+(q.1-1)) (y+(q.2-1)) else 0) = line n f x (y+1) := by
  have aux (a b m : Nat) :
      line m (fun r s => if pass i j (r,s) then f (x+(r-1)) (y+(s-1)) else 0)
        (a+1) (b+2) = line m f (x+a) (y+(b+1)) := by
    induction m generalizing a with
    | zero => simp [line,pass,Ne.symm ne]
    | succ m ih =>
      rw [head,head,ih (a+1)]
      simp [pass,Ne.symm ne,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      grind
  unfold diagonal
  rw [last,aux 0 0 n]
  simp [pass]

def stopped : Packet → Prop
  | .low 0 => True
  | _ => False

theorem halt (i j : Nat) (ne : i ≠ j) (p : Packet) (h : stopped p)
    (f : Test) (x y : Nat) : point p i j f x y = 0 := by
  match p with
  | .low 0 =>
    by_cases e : i<j
    · simp [point,Packet.read,diagonal,line,pass,e]
    · simp [point,Packet.read,diagonal,line,pass,e,tips,show j<i by omega]
  | .low (_+1) | .high _ | .inner _ => contradiction

/-- Choose a passive chain no better than the weighted average. Only
a later high packet needs a choice between two possible lengths. -/
theorem passive (i j x y : Nat) (ne : i ≠ j) (p : Packet) (ok : ¬ stopped p)
    (f : Test) : ∃ a u : Nat, a+u=p.width ∧ u≤1 ∧
      p.copies * line a f (x+p.shift) (y+p.shift+u) ≤ point p i j f x y := by
  match p with
  | .low 0 => exact False.elim (ok trivial)
  | .low (n+1) =>
    refine ⟨n,1,rfl,by decide,?_⟩
    unfold point
    rw [Packet.read, passive_edge _ _ _ _ _ ne]
    by_cases e : i<j
    · simp [Packet.copies,Packet.shift,e]
    · simp [Packet.copies,Packet.shift,e,tips,pass,show j<i by omega]
  | .high n =>
    unfold point
    rw [Packet.read, passive_edge _ _ _ _ _ ne]
    by_cases e : i<j
    · have val : tips n (fun q => if pass i j q then
          f (x+(q.1-1)) (y+(q.2-1)) else 0) = f (x+n+1) y := by
        simp [tips,pass,show ¬ j<i by omega,Ne.symm ne,Nat.add_assoc]
      rw [val, if_pos (by simp [e])]
      by_cases sign : 0 ≤ f (x+n+1) y
      · exact ⟨n,1,rfl,by decide,by simp only [Packet.copies,Packet.shift,Nat.add_zero]; omega⟩
      · refine ⟨n+1,0,rfl,by decide,?_⟩
        simp only [Packet.copies,Packet.shift,Nat.add_zero,last,Int.mul_add]
        have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n)
          (show f (x+n+1) y ≤ 0 by omega)
        rw [Int.add_mul ((n:Int)) 2 (f (x+n+1) y)]
        omega
    · exact ⟨n,1,rfl,by decide,by simp [e,Packet.copies,Packet.shift]⟩
  | .inner r =>
    refine ⟨r.width,0,rfl,by decide,?_⟩
    unfold point
    simp only [Packet.copies,Packet.shift,Packet.read,Int.one_mul,Nat.add_zero,diagonal]
    have aux (a b m : Nat) :
        line m (fun r s => if pass i j (r,s) then f (x+(r-1)) (y+(s-1)) else 0)
          (a+2) (b+2) = line m f (x+(a+1)) (y+(b+1)) := by
      induction m generalizing a with
      | zero => simp [line,pass,Ne.symm ne]
      | succ m ih =>
        rw [head,head,ih (a+1)]
        simp [pass,Ne.symm ne,Nat.add_comm,Nat.add_left_comm]
        grind
    rw [aux]
    exact Int.le_refl _

end Paired.Band
