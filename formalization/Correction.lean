import PassivePair
import BoundaryChains
namespace Paired.Band

def corner (k i j l n : Nat) :=
  test k (j+1) (i+1+(l+n+2)) + test k (j+1+(l+n+2)) (i+1)

theorem corner_read (k i j : Nat) (p q : Packet) :
    p.read false (fun w => q.read false (pairObs true (test k) (0,i+2) (j+2,0) w)) =
      match tipAt p false, tipAt q false with
      | some l, some n => corner k i j l n
      | _,_ => 0 := by
  rw [tip_read]
  · cases h : tipAt p false with
    | none => rfl
    | some l =>
      unfold tips
      dsimp only
      have e (w : Key) : q.read false (pairObs true (test k) (0,i+2) (j+2,0) w) =
          match tipAt q false with
          | some n => tips n (pairObs true (test k) (0,i+2) (j+2,0) w)
          | none => 0 := by
        apply tip_read
        intro a b ha hb
        simp [pairObs,extra,show a≠0 by omega,show b≠0 by omega]
      rw [e,e]
      cases hq : tipAt q false with
      | none => rfl
      | some n =>
        simp [corner,tips,pairObs,extra,xs4,ys4,excess,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · intro a b ha hb
    unfold pairObs extra
    simp [show a≠0 by omega,show b≠0 by omega,none_read]

theorem corners (k : Nat) (a b c d : Packet) :
    bothPair k true a b c d =
      match tipAt a true, tipAt b true, tipAt c false, tipAt d false with
      | some i,some j,some l,some n => corner k i j l n + corner k j i l n
      | _,_,_,_ => 0 := by
  unfold bothPair
  rw [pair_tips,pair_tips]
  cases tipAt a true <;> cases tipAt b true <;> try rfl
  simp only [Bool.not_true,corner_read]
  cases tipAt c false <;> cases tipAt d false <;> rfl

theorem corner_loss (k i j l n : Nat) (ord : i ≤ j)
    (loss : corner k i j l n + corner k j i l n < 0) :
    -2 ≤ corner k i j l n + corner k j i l n ∧
    i+j+l+n+2 = 2*k ∧ (j = i+l+n ∨ j = i+l+n+4) := by
  have aux (x y : Nat) : -1 ≤ mirror k x y ∧
      (mirror k x y < 0 → x+y=2*(k+1) ∧ (x=y+2 ∨ y=x+2)) := by
    unfold mirror test atom
    grind
  have h := aux (j+1) (i+1+(l+n+2))
  have g := aux (i+1) (j+1+(l+n+2))
  unfold mirror at h g
  unfold corner at *
  omega


theorem income_formula (a b c d : Packet) (k : Nat) :
    income a b c d k = b.copies * bulk a c d *
      restored a.width c.width d.width k (b.shift + base a c d) b.width := by
  unfold income
  rw [consume_comm a b,consume_eq,consume_out,consume_out,consume_out,consume_eq,consume_out,
    consume_out,consume_eq,consume_out,consume_eq,
    line_exchange a.width b.width,line_exchange c.width b.width,line_exchange d.width b.width]
  unfold bulk restored three base
  rw [show 1+b.shift+a.shift+c.shift+d.shift=b.shift+(a.shift+c.shift+d.shift)+1 by omega]
  simp only [Int.mul_assoc]

theorem high_core (j : Nat) (hj : 4 ≤ j) : Core.mk 1 (j-3) ∈ core j := by
  obtain ⟨m,rfl⟩ : ∃ m, j=m+4 := ⟨j-4,by omega⟩
  rw [core]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨⟨0,m+1⟩,?_,by simp [Core.grow]⟩
  rw [core]
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_flatten.mpr
  exact ⟨spill (m+2),by simp,by simp [spill]⟩

def refund (i j l n : Nat) : Packet :=
  if j=i+l+n+4 then .inner ⟨1,j-3⟩ else .high j

theorem corner_refund (k i j l n : Nat) (ord : i ≤ j)
    (loss : bothPair k true (.high i) (.high j) (.low l) (.low n) < 0) :
    let b := refund i j l n
    b ∈ packets j ∧ degree b = j+1 ∧
    0 ≤ income (.high i) b (.low l) (.low n) k +
      4 * bothPair k true (.high i) (.high j) (.low l) (.low n) := by
  simp only [corners,tipAt,↓reduceIte,Bool.false_eq_true] at loss ⊢
  obtain ⟨bound,deg,h⟩ := corner_loss k i j l n ord loss
  let b := refund i j l n
  have hb : b ∈ packets j ∧ degree b = j+1 ∧ 1 ≤ b.copies ∧
      i+1+l+n=b.width ∧ b.width+b.shift=k := by
    unfold b refund
    split
    · have m := high_core j (by omega)
      simp [packets,m,degree,Packet.width,Packet.shift,Packet.copies]
      omega
    · simp [packets,degree,Packet.width,Packet.shift,Packet.copies]
      omega
  refine ⟨hb.1,hb.2.1,?_⟩
  change 0 ≤ income (.high i) b (.low l) (.low n) k + _
  rw [income_formula]
  have ev : restored (i+1) l n k b.shift b.width = 1 := by
    unfold restored
    rw [(models_three (i+1) l n k).extend_line,if_pos (by omega),
      show (k:Int)+1-↑(b.shift+1) = ↑b.width by omega,Central.tight _ _ _ _ hb.2.2.2.1]
  change 0 ≤ b.copies * (((i:Int)+2)*(((l:Int)+2)*(n+2))) *
    restored (i+1) l n k b.shift b.width + _
  rw [ev,Int.mul_one]
  have mul (x y : Int) (hx : 2 ≤ x) (hy : 2 ≤ y) : 4 ≤ x*y :=
    Int.le_trans (show 4 ≤ x*2 by omega) (Int.mul_le_mul_of_nonneg_left hy (by omega))
  have t := mul (l+2) (n+2) (by omega) (by omega)
  have u := Int.mul_le_mul_of_nonneg_right (show (2:Int) ≤ i+2 by omega)
    (show 0 ≤ ((l:Int)+2)*(n+2) by omega)
  have v := Int.mul_le_mul_of_nonneg_right hb.2.2.1
    (show 0 ≤ ((i:Int)+2)*(((l:Int)+2)*(n+2)) by omega)
  change 0 ≤ _ + 4 * (corner k i j l n + corner k j i l n)
  omega

#print axioms corner_refund

end Paired.Band
