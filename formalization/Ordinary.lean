import Factor
namespace Paired.Band
open Central

def shortSide (i j x y h k : Nat) :=
  three x y 0 k (j+1+h) (i+1+h) + three x y 0 k (i+1+h) (j+1+h)

theorem weaker_side (i j k : Nat) (p q : Packet)
    (loss : bothPair k false (.low i) (.low j) p q < 0) :
    ∃ x y u v : Nat, x+2*u=p.width ∧ y+2*v=q.width ∧ u≤1 ∧ v≤1 ∧
      12*(p.copies*q.copies)*shortSide i j x y (p.shift+q.shift+u+v) k ≤
        bothPair k false (.low i) (.low j) p q := by
  rw [ordinary_form] at loss ⊢
  obtain ⟨x,u,hx,hu,hp⟩ := factor_choice p (factor q (mirror k)) (j+1) (i+1) (by omega)
  rw [factor_line] at hp
  have pos : 0 ≤ 2*p.copies := by have := p.pos; omega
  have neg : factor q (line x (mirror k)) (j+1+p.shift+u) (i+1+p.shift+u) < 0 := by
    apply Int.lt_of_not_ge
    intro e
    have := Int.mul_nonneg pos e
    omega
  obtain ⟨y,v,hy,hv,hq⟩ := factor_choice q _ _ _ neg
  refine ⟨x,y,u,v,hx,hy,hu,hv,?_⟩
  have g := Int.le_trans (Int.mul_le_mul_of_nonneg_left hq pos) hp
  have sym (n : Nat) (f : Test) : line n (symmTest f) = symmTest (line n f) := by
    funext a b
    unfold symmTest
    rw [diag_add,reverse_line n f]
  rw [show mirror k=symmTest (test k) from rfl,sym,sym,
    show j+1+p.shift+u+q.shift+v=j+1+(p.shift+q.shift+u+v) by omega,
    show i+1+p.shift+u+q.shift+v=i+1+(p.shift+q.shift+u+v) by omega,
    ← Int.mul_assoc,← Int.mul_assoc (2*p.copies),Int.mul_right_comm 2 p.copies 2,
    Int.mul_assoc (2*2) p.copies] at g
  change 4*(p.copies*q.copies)*shortSide i j x y (p.shift+q.shift+u+v) k ≤ _ at g
  rw [← show mirror k=symmTest (test k) from rfl] at g
  rw [Int.mul_assoc] at g ⊢
  omega

theorem recover_side (i j x y u v s k : Nat) (ord : i≤j) (hu : u≤1) (hv : v≤1)
    (neg : shortSide i j x y (s+u+v) k < 0) :
    shortSide i j x y (s+u+v) k = -1 ∧ j=i+x+y+2 ∧
    if u+v=0 then 1 ≤ restored i (x+2*u) (y+2*v) k (s+1) (j-2)
    else 1 ≤ restored i (x+2*u) (y+2*v) k s j := by
  let t := i+1+(s+u+v)
  unfold shortSide at *
  rw [show j+1+(s+u+v)=t+(j-i) by omega,models_ends] at neg ⊢
  split at neg
  next deg =>
    rw [if_pos deg]
    let m := k+1-t
    rw [show (k:Int)+1-t = (m:Int) by omega] at neg ⊢
    obtain ⟨len,one⟩ := pair_loss x y (j-i) m (by omega) neg
    refine ⟨one,by omega,?_⟩
    have eq : j+2-(i+2)=j-i := by omega
    rw [← eq] at neg
    obtain ⟨_,_,gain⟩ := ordinary_recovery (i+2) (j+2) x y u v m (by omega) (by omega) hu hv (by omega) neg

    split
    next h =>
      rw [if_pos h,if_pos h] at gain
      unfold restored
      rw [(models_three _ _ _ _).extend_line,if_pos (by omega),
        show (k:Int)+1-↑(s+1+1:Nat) = ↑(j+2-4:Nat) by omega,show j-2=j+2-4 by omega]
      exact gain
    next h =>
      rw [if_neg h,if_neg h] at gain
      unfold restored
      rw [(models_three _ _ _ _).extend_line,if_pos (by omega),
        show (k:Int)+1-↑(s+1:Nat) = ↑(j+2-3+(u+v):Nat) by omega]
      exact gain
  next => omega


def firstInner (j : Nat) : Packet := .inner ⟨0,j-2⟩

theorem ordinary_refund (i j k : Nat) (p q : Packet) (ord : i≤j)
    (loss : bothPair k false (.low i) (.low j) p q < 0) :
    i+2≤j ∧ -12*(p.copies*q.copies) ≤ bothPair k false (.low i) (.low j) p q ∧
      (((i:Int)+2)*(((j:Int)+2)*(p.copies*q.copies)) ≤ income (.low i) (.low j) p q k ∨
        (j=i+p.width+q.width+2 ∧
        ((i:Int)+2)*(p.copies*q.copies) ≤ income (.low i) (firstInner j) p q k)) := by
  obtain ⟨x,y,u,v,hx,hy,hu,hv,h⟩ := weaker_side i j k p q loss
  have w := Int.mul_nonneg p.pos q.pos
  have neg : shortSide i j x y (p.shift+q.shift+u+v) k < 0 := by
    apply Int.lt_of_not_ge
    intro e
    have := Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 12 by decide) w) e
    omega
  obtain ⟨drop,len,gain⟩ := recover_side i j x y u v (p.shift+q.shift) k ord hu hv neg
  rw [drop,Int.mul_neg_one] at h
  refine ⟨by omega,by rw [Int.neg_mul]; omega,?_⟩
  rw [hx,hy] at gain
  have pos := Int.mul_nonneg (show (0:Int) ≤ i+2 by omega) w
  split at gain
  · right
    refine ⟨by omega,?_⟩
    rw [income_formula]
    change _ ≤ 1 * (((i:Int)+2)*(p.copies*q.copies)) *
      restored i p.width q.width k (1+(0+p.shift+q.shift)) (j-2)
    rw [Int.one_mul,show 1+(0+p.shift+q.shift)=p.shift+q.shift+1 by omega]
    exact Int.le_trans (Int.le_of_eq (Int.mul_one _).symm) (Int.mul_le_mul_of_nonneg_left gain pos)
  · left
    rw [income_formula]
    change _ ≤ ((j:Int)+2) * (((i:Int)+2)*(p.copies*q.copies)) *
      restored i p.width q.width k (0+(0+p.shift+q.shift)) j
    rw [Nat.zero_add,Nat.zero_add,Int.mul_left_comm ((i:Int)+2)]
    exact Int.le_trans (Int.le_of_eq (Int.mul_one _).symm)
      (Int.mul_le_mul_of_nonneg_left gain (Int.mul_nonneg (by omega) pos))

#print axioms ordinary_refund

end Paired.Band
