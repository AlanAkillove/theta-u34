import DoubleLoss
namespace Paired.Band.Theta.Many

theorem penultimate (ns ms : List Nat) (x n r : Nat) (hr : ns.length=r+3)
    (hx : 2≤x) (big : ∀ m ∈ ns, x≤m) (pos : ∀ m ∈ ms, 0<m) :
    x^(2*r+4)*n≤4^ns.length*box (ns++n::ms) (mark (r+2)) := by
  let xs := List.replicate (r+1) 2 ++ [1,1]
  have e : xs.sum=2*r+4 := by simp [xs,(rep (r+1)).1]; omega
  rw [split_box,← e]
  apply pick_scaled n ns xs _ x hx big (by simp [xs,hr]) (by
    intro a ha; simp [xs] at ha; grind)
  rw [box]
  apply Nat.le_trans _ (one_term n 1 _)
  rw [choose_one_eq]
  apply Nat.le_mul_of_pos_right
  apply suffix_pick ms 1 (by decide) pos
  have u := rep (r+1)
  have v := rep ms.length
  have eq : support (xs++1::List.replicate ms.length 1)=r+4+ms.length := by
    simp [support,xs] at u v ⊢; omega
  simp only [mark,rk,eq,List.length_append,List.length_cons,List.sum_append,List.sum_cons,
    e,List.length_replicate]
  rw [show xs.length=r+3 by simp [xs],v.2.2.1]
  split <;> omega

theorem all_pairs (ns ms : List Nat) (x n : Nat) (hx : 2≤x) (hn : 2≤n)
    (big : ∀ m ∈ ns, x≤m) (pos : ∀ m ∈ ms, 0<m) (fixed : 0<ms.length) :
    x^(2*ns.length)*n^2≤4^(ns.length+1)*box (ns++n::ms) (mark (ns.length+1)) := by
  have aux : x^(2*ns.length)*choose n 2≤4^ns.length*box (ns++n::ms) (mark (ns.length+1)) := by
    rw [split_box,← (rep ns.length).1]
    apply pick_scaled _ ns (List.replicate ns.length 2) _ x hx big (by simp) (by
      intro a ha; simp at ha; omega)
    rw [box]
    apply Nat.le_trans _ (one_term n 2 _)
    apply Nat.le_mul_of_pos_right
    apply suffix_pick ms 0 (by decide) pos
    have u := rep ns.length
    have v := rep ms.length
    have eq : support (List.replicate ns.length 2++2::List.replicate ms.length 0)=ns.length+1 := by
      simp [support] at u v ⊢
    simp only [mark,rk,eq,List.sum_append,List.length_append,List.length_replicate,List.length_cons,
      List.sum_cons,u.1,v.2.2.2.2.1]
    rw [if_pos] <;> simp <;> omega
  have h := Nat.mul_le_mul_left (x^(2*ns.length)) (two_bound n n 2 hn (by omega) (.inr rfl))
  rw [Nat.pow_succ 4 ns.length]
  apply Nat.le_trans h
  have := Nat.mul_le_mul_left 4 aux
  clear big pos
  grind

theorem second_compare (r t M a b c S : Nat) (ht : 0<t)
    (lo : (t^4)^(2*r+4)*t^3≤4^(r+3)*a)
    (hi : (t^4)^(2*(r+3))*(t^3)^2≤4^(r+3+1)*c)
    (mid : b≤((r+5)*t^4)^(2*(r+3))*S)
    (large : M*(4^(r+3)*4^(r+3+1))*((r+5)^(2*(r+3))*S)^2<t) :
    M*b^2<a*c := by
  let k := 2*(r+3)
  have h := Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos (n:=8*k) ht)
  have y := Nat.mul_le_mul lo hi
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add] at y
  have e : 4*(2*r+4)+3+(4*(2*(r+3))+3*2)=8*k+1 := by unfold k; omega
  rw [e,Nat.pow_succ] at y
  have g := Nat.pow_le_pow_left mid 2
  rw [Nat.mul_pow (r+5),Nat.mul_right_comm,Nat.mul_pow _ _ 2,← Nat.pow_mul,
      ← Nat.pow_mul,show 4*(2*(r+3)*2)=8*k by unfold k; omega] at g
  have w := Nat.mul_le_mul_left (4^(r+3)*4^(r+3+1)*M) g
  apply Nat.lt_of_mul_lt_mul_left (a:=4^(r+3)*4^(r+3+1))
  clear lo hi mid large ht e g
  grind

/-- One fixed family works for every factor M, however large. -/
theorem power_pair (r : Nat) (ms : List Nat) (fixed : 0<ms.length)
    (pos : ∀ m ∈ ms, 0<m) (M : Nat) :
    ∃ N : Nat, ∀ t : Nat, N≤t →
      let ns := List.replicate (r+3) (t^4) ++ t^3::ms
      let h := fun j => (flats ns j).length
      M*h (r+2)^2 < h (r+1)*h (r+3) ∧
      M*h (r+3)^2 < h (r+2)*h (r+4) := by
  let D := M*(4^(r+3)*4^(r+3+1))*((r+5)^(2*(r+3))*2^ms.sum)^2
  refine ⟨D+ratio r M ms+2,?_⟩
  intro t ht
  have h : 2≤t := by omega
  have hn : 2≤t^3 := Nat.le_trans (by decide : 2≤2^3) (Nat.pow_le_pow_left h _)
  have hx : t^3≤t^4 := by
    rw [Nat.pow_succ t 3]
    simpa using Nat.mul_le_mul_left (t^3) (show 1≤t by omega)
  constructor
  · have a := first_loss_for r (t^3) M t ms pos hn (by omega)
    simpa only [Nat.mul_comm t (t^3),← Nat.pow_succ] using a
  let as := List.replicate (r+3) (t^4)
  have len : as.length=r+3 := by simp [as]
  have big : ∀ m ∈ as, t^4≤m := by intro m hm; simp [as] at hm; omega
  have good : ∀ m ∈ as++t^3::ms, 0<m := by
    intro m hm
    rcases List.mem_append.mp hm with a|a
    · have := big m a; omega
    · rcases List.mem_cons.mp a with b|b
      · omega
      · exact pos m b
  have lo := penultimate as ms (t^4) (t^3) r len (by omega) big pos
  have hi := all_pairs as ms (t^4) (t^3) (by omega) hn big pos fixed
  have u := upper (as++[t^3]) ms (r+3) (2*(r+3)) (by simp [len]; omega)
  rw [List.append_assoc,List.singleton_append,List.sum_append] at u
  have size : as.sum+[t^3].sum+1≤(r+5)*t^4 := by
    simp only [as,List.sum_replicate_nat,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [show r+5=r+3+2 by omega,Nat.add_mul (r+3)]
    omega
  have mid := Nat.le_trans u (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _))
  rw [len] at lo hi
  dsimp only
  rw [graphic_box _ good,graphic_box _ good,graphic_box _ good]
  exact second_compare r t M _ _ _ _ (by omega) lo hi mid (show D<t by omega)

#print axioms power_pair
end Paired.Band.Theta.Many
