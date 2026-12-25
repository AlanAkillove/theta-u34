import Passive
namespace Paired.Band

theorem point_zero (p : Packet) (i j : Nat) : point p i j (fun _ _ => 0) = fun _ _ => 0 := by
  funext x y
  simp only [point,ite_self]
  exact (p.linear _).1

theorem pull (p q : Packet) (i j : Nat) (f : Test) :
    point p i j (point q i i f) = point q i i (point p i j f) := by
  have e : point q i i f =
      if pure q then (fun _ _ => 0) else (fun x y => f (x+(q.width+1)) (y+0)) := by
    funext x y
    rw [marked]
    split <;> simp [Nat.add_assoc]
  funext x y
  rw [e, marked q]
  split
  · rw [point_zero]
  · rw [point_trans]; simp [Nat.add_assoc]

theorem line_exchange (m n : Nat) (f : Test) : line m (line n f) = line n (line m f) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    cases n with
    | zero => rfl
    | succ n =>
      funext x y
      rw [join,join n m,ih,Nat.add_comm m n]

theorem consume_line (n : Nat) (p : Packet) (f : Test) (x y : Nat) :
    line n (consume p f) x y =
      p.copies * line n (line p.width f) (x+p.shift) (y+p.shift) := by
  induction n generalizing x with
  | zero => exact consume_eq _ _ _ _
  | succ n ih =>
    rw [head,consume_eq,ih,head,Int.mul_add]
    rw [show y+n+1+p.shift=y+p.shift+n+1 by omega,
      show x+1+p.shift=x+p.shift+1 by omega]

theorem consume_comm (p q : Packet) (f : Test) :
    consume p (consume q f) = consume q (consume p f) := by
  funext x y
  rw [consume_eq,consume_line,consume_eq,consume_line,line_exchange,
    Int.mul_left_comm,show x+p.shift+q.shift=x+q.shift+p.shift by omega,
    show y+p.shift+q.shift=y+q.shift+p.shift by omega]

theorem consume_out (n : Nat) (p : Packet) (f : Test) :
    line n (consume p f) = consume p (line n f) := by
  funext x y
  rw [consume_line,consume_eq,line_exchange]

theorem line_swap_test (f : Test) (n : Nat) (x y : Nat) :
    line n (fun i j => f j i) x y = line n f y x := reverse_line n f x y

theorem translated (f : Test) (n a b x y : Nat) :
    line n (fun i j => f (i+a) (j+b)) x y = line n f (x+a) (y+b) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [head,ih,head]
    rw [show y+n+1+b=y+b+n+1 by omega,show x+1+a=x+a+1 by omega]

theorem three_sides (a b c k x y : Nat) :
    line c (line b (line a (sides k))) x y =
    three a b c k (x+1) y + three a b c k y (x+1) := by
  have e (n : Nat) (f : Test) :
      line n (fun i j => f (i+1) j + f j (i+1)) =
        fun i j => line n f (i+1) j + line n f j (i+1) := by
    funext i j
    rw [diag_add]
    have t := translated f n 1 0 i j
    have s := translated (fun x y => f y x) n 1 0 i j
    simp only [Nat.add_zero] at t s
    rw [reverse_line n f (i+1) j] at s
    rw [t,s]
  unfold sides three
  rw [e,e,e]

def bulk (p q r : Packet) := p.copies * (q.copies * r.copies)
def base (p q r : Packet) := p.shift+q.shift+r.shift

theorem passive_three (i j l n k w : Nat) (p q r : Packet)
    (ij : i ≠ j) (il : i ≠ l) (in' : i ≠ n)
    (hp : ¬ stopped p) (hq : ¬ stopped q) (hr : ¬ stopped r) :
    ∃ a b c u v z : Nat, a+u = p.width ∧ b+v=q.width ∧ c+z=r.width ∧ u+v+z≤3 ∧
      bulk p q r * orientedValue a b c k (base p q r) (w+2) (u+v+z) ≤
      point p i j (point q i l (point r i n (sides k))) (w+1) 0 := by
  obtain ⟨a,u,ap,au,pa⟩ := passive i j (w+1) 0 ij p hp (point q i l (point r i n (sides k)))
  rw [point_line,point_line r] at pa
  obtain ⟨b,v,bq,bv,pb⟩ := passive i l (w+1+p.shift) (0+p.shift+u) il q hq
    (point r i n (line a (sides k)))
  rw [point_line] at pb
  obtain ⟨c,z,cr,cz,pc⟩ := passive i n (w+1+p.shift+q.shift) (0+p.shift+u+q.shift+v) in' r hr
    (line b (line a (sides k)))
  refine ⟨a,b,c,u,v,z,ap,bq,cr,by omega,?_⟩
  rw [three_sides] at pc
  unfold bulk orientedValue base
  rw [show p.shift+q.shift+r.shift+(w+2) = w+1+p.shift+q.shift+r.shift+1 by omega,
      show p.shift+q.shift+r.shift+(u+v+z) = 0+p.shift+u+q.shift+v+r.shift+z by omega,
      Int.mul_assoc,Int.mul_assoc]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.le_trans (Int.mul_le_mul_of_nonneg_left pc q.pos) pb) p.pos) pa

#print axioms passive_three


def income (p q r s : Packet) (k : Nat) :=
  consume p (consume q (consume r (consume s (test k)))) 1 1

theorem income_low (w : Nat) (p q r : Packet) (k : Nat) :
    income (.low w) p q r k = ((w:Int)+2) * bulk p q r *
      restored p.width q.width r.width k (base p q r) w := by
  unfold income
  rw [consume_eq,consume_out,consume_out,consume_out,consume_eq,consume_out,
    consume_out,consume_eq,consume_out,consume_eq]
  rw [show (Packet.low w).width=w from rfl,show (Packet.low w).shift=0 from rfl,
    show (Packet.low w).copies=(w:Int)+2 from rfl,Nat.add_zero,
    line_exchange p.width w, line_exchange q.width w, line_exchange r.width w]
  unfold bulk restored three base
  rw [show 1+p.shift+q.shift+r.shift=p.shift+q.shift+r.shift+1 by omega]
  simp only [Int.mul_assoc]

def lossAt (i j l n k : Nat) (s p q r : Packet) :=
  point s i i (point p i j (point q i l (point r i n (sides k)))) 0 0

def weight4 (s p q r : Packet) := s.copies * bulk p q r
def width4 (s p q r : Packet) := s.width+p.width+q.width+r.width

def Controls (I W : Int) (S : Nat) (s : Packet) (M : Int) : Prop :=
  M < 0 → ¬ pure s ∧ W ≤ I ∧ 0 ≤ W+s.copies*M ∧
    (I < 2*W → 2*s.width=S)

theorem stopped_zero (i j l n k : Nat) (s p q r : Packet)
    (ij : i ≠ j) (il : i ≠ l) (in' : i ≠ n)
    (hit : stopped p ∨ stopped q ∨ stopped r) :
    lossAt i j l n k s p q r = 0 := by
  have e (a : Packet) (z : Nat) (f : Test) (ne : i ≠ z) (st : stopped a) :
      point a i z f = fun _ _ => 0 := funext fun _ => funext fun _ => halt _ _ ne _ st _ _ _
  unfold lossAt
  rcases hit with h|h|h
  · rw [e p _ _ ij h,point_zero]
  · rw [e q _ _ il h,point_zero,point_zero]
  · rw [e r _ _ in' h,point_zero,point_zero,point_zero]

theorem control (i j l n k : Nat) (s p q r : Packet)
    (ij : i ≠ j) (il : i ≠ l) (in' : i ≠ n) :
    Controls (income s p q r k) (weight4 s p q r) (width4 s p q r) s
      (lossAt i j l n k s p q r) := by
  intro neg
  have good : ¬(stopped p ∨ stopped q ∨ stopped r) := by
    intro h
    rw [stopped_zero _ _ _ _ _ _ _ _ _ ij il in' h] at neg
    omega
  have lo : ¬ pure s := by
    intro e
    unfold lossAt at neg
    rw [marked,if_pos e] at neg
    omega
  refine ⟨lo,?_⟩
  have ex : ∃ w, s = .low w := by cases s <;> simp_all [pure]
  obtain ⟨w,rfl⟩ := ex
  obtain ⟨a,b,c,u,v,z,ap,bq,cr,lim,m⟩ :=
    passive_three i j l n k w p q r ij il in' (by grind) (by grind) (by grind)
  have lb : bulk p q r * orientedValue a b c k (base p q r) (w+2) (u+v+z) ≤
      lossAt i j l n k (.low w) p q r := by
    unfold lossAt
    rw [marked,if_neg lo]
    simpa only [Packet.width,Nat.zero_add] using m
  have nn : 0 ≤ bulk p q r := Int.mul_nonneg p.pos (Int.mul_nonneg q.pos r.pos)
  have drop : orientedValue a b c k (base p q r) (w+2) (u+v+z) < 0 := by
    apply Int.lt_of_not_ge
    intro h
    have := Int.mul_nonneg nn h
    omega
  obtain ⟨one,pos,half⟩ := shifted_recovery a b c k (base p q r) w u v z lim drop
  rw [one,Int.mul_neg_one] at lb
  rw [ap,bq,cr] at pos half
  rw [income_low]
  unfold weight4 width4
  rw [show (Packet.low w).width=w from rfl,show (Packet.low w).copies=(w:Int)+2 from rfl]
  have h2 : 0 ≤ (w:Int)+2 := by omega
  have W := Int.mul_nonneg h2 nn
  refine ⟨?_,?_,?_⟩
  · simpa using Int.mul_le_mul_of_nonneg_left pos W
  · rw [← Int.mul_add]
    exact Int.mul_nonneg h2 (by omega)
  · intro h
    have lt : restored p.width q.width r.width k (base p q r) w < 2 := by
      apply Int.lt_of_not_ge
      intro ge
      have := Int.mul_le_mul_of_nonneg_left ge W
      omega
    have := half (by omega)
    omega

#print axioms control

end Paired.Band
