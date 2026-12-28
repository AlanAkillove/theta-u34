import Correction
namespace Paired.Band

theorem factor_line (p : Packet) (n : Nat) (f : Test) :
    line n (factor p f) = factor p (line n f) := by
  funext x y
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [head,ih]
    unfold factor gate
    rw [← read_add]
    congr 1
    funext q
    rw [head,← Int.mul_add]
    split
    · simp
    · rw [show y+n+1+(q.2-1)=y+(q.2-1)+n+1 by omega,
          show x+1+(q.1-1)=x+(q.1-1)+1 by omega]

def symmTest (f : Test) : Test := fun x y => f x y + f y x

theorem factor_symm (p : Packet) (f : Test) :
    symmTest (factor p f) = factor p (symmTest f) := by
  funext x y
  unfold symmTest factor
  rw [← read_flip p true (fun q => halves q * gate f y x q.1 q.2),← read_add]
  congr 1
  funext q
  simp only [gate,halves,or_comm (a:=q.2=0),or_comm (a:=q.2=1)]
  by_cases h : q.1=1 ∨ q.2=1 <;> simp [h,Int.mul_add]

theorem ordinary_form (i j k : Nat) (p q : Packet) :
    bothPair k false (.low i) (.low j) p q =
      3 * factor p (factor q (mirror k)) (j+1) (i+1) := by
  rw [bothPair,pair_tips,pair_tips]
  change p.read true _ + p.read true _ = _
  rw [Bool.not_false,factor_form,factor_form,← Int.mul_add]
  exact congrArg (fun f : Test => 3 * f (j+1) (i+1))
    ((factor_symm p (factor q (test k))).trans (congrArg (factor p) (factor_symm q (test k))))

theorem diag_halves (a n x y : Nat) (f : Test) :
    diagonal (a+1) n (fun q => halves q * gate f x y q.1 q.2) =
      2 * line n (gate f x y) (a+1) (a+1) := by
  have aux (b c : Nat) :
      line n (fun r s => halves (r,s) * gate f x y r s) (b+1) (c+1) =
      2 * line n (gate f x y) (b+1) (c+1) := by
    induction n generalizing b with
    | zero => simp [line,halves]
    | succ n ih =>
      rw [head,head,ih (b+1),Int.mul_add]
      simp [halves]
  exact aux a a


theorem cheaper (c a b : Int) (hc : 1 ≤ c) :
    c*a ≤ c*a+b ∨ c*(b+a) ≤ c*a+b := by
  by_cases h : 0 ≤ b
  · exact Or.inl (by omega)
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c-1 by omega) (show b ≤ 0 by omega)
    rw [Int.sub_mul,Int.one_mul] at this
    right
    rw [Int.mul_add]
    omega

theorem factor_choice (p : Packet) (f : Test) (x y : Nat) (loss : factor p f x y < 0) :
    ∃ a u : Nat, a+2*u=p.width ∧ u≤1 ∧
      2*p.copies * line a f (x+p.shift+u) (y+p.shift+u) ≤ factor p f x y := by
  unfold factor at *
  match p with
  | .inner r =>
    refine ⟨r.width,0,rfl,by decide,?_⟩
    rw [Packet.read,diag_halves,trimmed]
    simp [Packet.copies,Packet.shift]
  | .low 0 | .low 1 => simp [Packet.read,diagonal,line,gate] at loss
  | .low (n+2) =>
    refine ⟨n,1,rfl,by decide,?_⟩
    rw [Packet.read,diag_halves 0,strip,trimmed _ _ _ 0]
    simp [Packet.copies,Packet.shift,Int.mul_assoc,Int.mul_left_comm]
  | .high 0 =>
    refine ⟨1,0,rfl,by decide,?_⟩
    simp [Packet.read,diagonal,line,gate,tips,halves,Packet.copies,Packet.shift] at loss ⊢
    omega
  | .high (n+1) =>
    rw [Packet.read,diag_halves 0,strip,trimmed _ _ _ 0]
    simp only [tips,halves,gate,if_pos,or_true,true_or,Nat.succ_ne_zero,
      Nat.add_zero,Nat.reduceSub,Int.one_mul]
    let c := 2*((n:Int)+1+2)
    have aux := cheaper c (line n f (x+1) (y+1)) (f x (y+(n+2))+f (x+(n+2)) y) (by unfold c; omega)
    have e : line (n+2) f x y = (f x (y+(n+2))+f (x+(n+2)) y)+line n f (x+1) (y+1) := by
      rw [head,last]
      simp only [Nat.add_comm,Nat.add_left_comm,Nat.reduceAdd]
      omega
    rw [← e] at aux
    rcases aux with h | h
    · refine ⟨n,1,rfl,by decide,?_⟩
      simpa [c,Packet.copies,Packet.shift,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,Nat.add_assoc] using h
    · refine ⟨n+2,0,rfl,by decide,?_⟩
      simpa [c,Packet.copies,Packet.shift,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,Nat.add_assoc] using h

end Paired.Band
