import Rates
namespace Paired.Band

theorem regular_rate {I E : Int} {a b c d : Axis} (pos : 0≤I)
    (h : Rated I E a b c d) (ha : 0<a.2) :
    0 ≤ 12*I+15*E ∧ (E<0 → a.2+2≤b.2) ∧ (5≤b.2 → 0≤12*I+21*E) := by
  by_cases neg : E < 0
  · obtain ⟨_,_,len,_,_,_,u,v,_⟩ := h neg
    exact ⟨u ha,fun _ => len,v ha⟩
  · omega

theorem positive_six (I A B C D E F : Int) (a b c d : Axis)
    (pos : 0≤I) (ha : 0<a.2) (ab : a.2≤b.2) (bc : b.2≤c.2) (_cd : c.2≤d.2)
    (hA : Rated I A a b c d) (hB : Rated I B a c b d) (hC : Rated I C a d b c)
    (hD : Rated I D b c a d) (hE : Rated I E b d a c) (hF : Rated I F c d a b) :
    0≤12*I+3*(A+B+C+D+E+F) := by
  -- Sum over triangular faces. Each edge occurs twice.
  have face {x y z : Nat} {P Q R : Int} (hx : 0<x)
      (p : 0 ≤ 12*I+15*P ∧ (P<0 → x+2≤y) ∧ (5≤y → 0≤12*I+21*P))
      (q : 0 ≤ 12*I+15*Q ∧ (Q<0 → x+2≤z) ∧ (5≤z → 0≤12*I+21*Q))
      (r : 0 ≤ 12*I+15*R ∧ (R<0 → y+2≤z) ∧ (5≤z → 0≤12*I+21*R)) :
      0 ≤ 12*I+6*(P+Q+R) := by omega
  have hb : 0<b.2 := by omega
  have u := regular_rate pos hA ha
  have v := regular_rate pos hB ha
  have w := regular_rate pos hC ha
  have r := regular_rate pos hD hb
  have s := regular_rate pos hE hb
  have t := regular_rate pos hF (by omega)
  have := face ha u v r
  have := face ha u w s
  have := face ha v w t
  have := face hb r s t
  omega

theorem small_rate {I E : Int} {a b c d : Axis} (pos : 0≤I)
    (h : Rated I E a b c d) :
    0 ≤ 12*I+4*E ∧ (b≠(2,2) → 0≤12*I+8*E) ∧
    (c=(2,2) ∨ d=(2,2) → 0≤12*I+6*E) := by
  by_cases neg : E<0
  · obtain ⟨_,hb,_,_,_,u,_,_,v,w⟩ := h neg
    exact ⟨u,fun ne => v (fun e => ne (Prod.ext (hb.symm.trans e) e)),w⟩
  · omega

theorem zero_six (I A B C D E F : Int) (a b c d : Axis)
    (pos : 0≤I) (ha : a.2=0)
    (hA : Rated I A a b c d) (hB : Rated I B a c b d) (hC : Rated I C a d b c)
    (hD : Rated I D b c a d) (hE : Rated I E b d a c) (hF : Rated I F c d a b) :
    0≤12*I+2*(A+B+C+D+E+F) := by
  have z {M : Int} {x y w : Axis} (h : Rated I M x y a w) : 0≤M := by
    apply Int.le_of_not_gt
    intro e
    have := (h e).2.2.2.1
    omega
  have := z hD
  have := z hE
  have := z hF
  obtain ⟨pa,qa,sa⟩ := small_rate pos hA
  obtain ⟨pb,qb,sb⟩ := small_rate pos hB
  obtain ⟨pc,qc,sc⟩ := small_rate pos hC
  -- Above a sixth, the partner must be the only size-four one.
  -- Each other edge then saves a twenty-fourth of the row.
  have spare {P Q R : Int} {y z : Axis}
      (hs : y=(2,2) ∨ z=(2,2) → 0≤12*I+6*P)
      (hq : y≠(2,2) → 0≤12*I+8*Q) (hr : z≠(2,2) → 0≤12*I+8*R)
      (h : 12*I+6*P < 0) : 0≤12*I+8*Q ∧ 0≤12*I+8*R :=
    ⟨hq (fun e => (Int.not_le.mpr h) (hs (.inl e))),
     hr (fun e => (Int.not_le.mpr h) (hs (.inr e)))⟩
  have := spare sa qb qc
  have := spare sb qa qc
  have := spare sc qa qb
  omega

def Simple (I E : Int) (a b : Axis) := E<0 → lowAt a ∧ lowAt b ∧ 0≤12*I+4*E

theorem simple {I E : Int} {a b c d : Axis} (h : Rated I E a b c d) : Simple I E a b := by
  intro e
  obtain ⟨u,v,_,_,_,m,_⟩ := h e
  exact ⟨u,v,m⟩

theorem corrected_six (I A B C D E F U V W X Y Z : Int) (a b c d : Axis)
    (pos : 0≤I)
    (hA : Simple I A a b) (hB : Simple I B a c) (hC : Simple I C a d)
    (hD : Simple I D b c) (hE : Simple I E b d) (hF : Simple I F c d)
    (hU : Corrected I U a b c d) (hV : Corrected I V a c b d) (hW : Corrected I W a d b c)
    (hX : Corrected I X b c a d) (hY : Corrected I Y b d a c) (hZ : Corrected I Z c d a b)
    (neg : U<0 ∨ V<0 ∨ W<0 ∨ X<0 ∨ Y<0 ∨ Z<0) :
    0≤12*I+3*(A+B+C+D+E+F+(U+V+W+X+Y+Z)) := by
  unfold Simple lowAt at hA hB hC hD hE hF
  unfold Corrected highAt lowAt at hU hV hW hX hY hZ
  rcases neg with u|v|w|x|y|z
  · obtain ⟨_,_,_,_,_⟩ := hU u; omega
  · obtain ⟨_,_,_,_,_⟩ := hV v; omega
  · obtain ⟨_,_,_,_,_⟩ := hW w; omega
  · obtain ⟨_,_,_,_,_⟩ := hX x; omega
  · obtain ⟨_,_,_,_,_⟩ := hY y; omega
  · obtain ⟨_,_,_,_,_⟩ := hZ z; omega


def six (k : Nat) (l : Bool) (a b c d : Axis) :=
  edge k l a b c d + edge k l a c b d + edge k l a d b c +
  edge k l b c a d + edge k l b d a c + edge k l c d a b

def ledger (k : Nat) (a b c d : Axis) :=
  let I := funds k a b c d
  let B := six k false a b c d + six k true a b c d
  0 ≤ 12*I+2*B ∧ (0<a.2 ∧ 0<b.2 ∧ 0<c.2 ∧ 0<d.2 → 0 ≤ 12*I+3*B)

theorem sorted_ledger (k : Nat) (a b c d : Axis) (ab : a.2≤b.2) (bc : b.2≤c.2) (cd : c.2≤d.2) :
    ledger k a b c d := by
  have pos := funds_pos k a b c d
  have A := rated k a b c d ab
  have B := rated k a c b d (by omega)
  have C := rated k a d b c (by omega)
  have D := rated k b c a d bc
  have E := rated k b d a c (by omega)
  have F := rated k c d a b cd
  have U := corrected k a b c d ab
  have V := corrected k a c b d (by omega)
  have W := corrected k a d b c (by omega)
  have X := corrected k b c a d bc
  have Y := corrected k b d a c (by omega)
  have Z := corrected k c d a b cd
  rw [funds23] at B V
  rw [funds23,funds34] at C W
  rw [funds23,funds12] at D X
  rw [funds23,funds12,funds34] at E Y
  rw [funds23,funds12,funds34,funds23] at F Z
  unfold ledger six
  dsimp only
  by_cases neg : edge k true a b c d < 0 ∨ edge k true a c b d < 0 ∨
      edge k true a d b c < 0 ∨ edge k true b c a d < 0 ∨ edge k true b d a c < 0 ∨
      edge k true c d a b < 0
  · have h := corrected_six _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d pos
      (simple A) (simple B) (simple C) (simple D) (simple E) (simple F) U V W X Y Z neg
    omega
  · by_cases ha : 0<a.2
    · have := positive_six _ _ _ _ _ _ _ a b c d pos ha ab bc cd A B C D E F
      omega
    · have := zero_six _ _ _ _ _ _ _ a b c d pos (by omega) A B C D E F
      omega

#print axioms sorted_ledger

end Paired.Band
