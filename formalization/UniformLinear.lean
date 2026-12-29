import Crossing
import LinearBound
namespace Paired.Band.Theta.Many

/-- The slope budgets forbid a second switch after a gap. -/
theorem no_return (b c d e x y u v L : Nat) (vp : 0<v)
    (span : u≤L*v) (left : c≤u*b) (right : v*d≤L*e)
    (order : x*e≤c*y) (first : L*b<x) (last : L*y<d) : False := by
  have small : c≤v*x := by
    have f := Nat.le_trans left (Nat.mul_le_mul_right b span)
    rw [Nat.mul_comm L v,Nat.mul_assoc] at f
    exact Nat.le_trans f (Nat.mul_le_mul_left v (Nat.le_of_lt first))
  have big : v*y<e := by
    have f := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left last vp) right
    rw [Nat.mul_left_comm] at f
    exact Nat.lt_of_mul_lt_mul_left f
  have t := Nat.le_trans order (Nat.mul_le_mul_right y small)
  rw [Nat.mul_comm v x,Nat.mul_assoc] at t
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left big (show 0<x by omega)) t

theorem large_range (ns : List Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length)
    (j : Nat) (pj : 1≤j) (bad : large ns j) : 2≤j ∧ j≤ns.length-2 := by
  have lo : j<ns.length-1 := by
    apply Nat.lt_of_not_ge
    intro hi
    exact Nat.not_lt_of_ge (high_linear ns j pos two hi) bad
  have u : j≠1 := by
    intro e
    subst j
    have t := (low_flip ns 0 pos two (by omega) bad).1
    simp [shift] at t
  omega

theorem large_near (ns : List Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length)
    (j k : Nat) (pj : 1≤j) (le : j≤k) (a : large ns j) (b : large ns k) : k≤j+1 := by
  have r := large_range ns pos two j pj a
  have t := large_range ns pos two k (by omega) b
  apply Nat.le_of_not_lt
  intro far
  have ne : (flats ns (k+1)).length≠0 := by
    intro e; unfold large at b; simp [e] at b
  have space := available ns k two ne
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q, k=q+2 := ⟨k-2,by omega⟩
  have one := (low_flip ns i pos two (by omega) a).2.1
  have other := (low_flip ns (q+1) pos two (by omega) b).2.2
  have ord := (products ns pos).2.2.1 (i+2) (q+1) (by omega)
  rw [Nat.mul_comm (Arow ns (q+1))] at ord
  let v := ns.sum-(ns.length+q)
  have vp : 0<v := by unfold v; omega
  have span : ns.sum-(ns.length+(i+1))≤(2*ns.length-3)*v := by
    have w := Nat.mul_le_mul_left (2*ns.length-4) (show 1≤v by omega)
    rw [show 2*ns.length-3=2*ns.length-4+1 by omega,Nat.add_mul,Nat.one_mul]
    unfold v at *
    omega
  have left := (slopes ns (i+1)).1
  have right := (slopes ns q).2
  have short := Nat.le_trans (Nat.le_mul_of_pos_left (Arow ns (i+2))
    (show 0<i+2 by omega)) left
  have long := Nat.le_trans right (Nat.mul_le_mul_right (Arow ns (q+1))
    (show 2*(q+1)≤2*ns.length-3 by omega))
  exact no_return _ _ _ _ _ _ _ _ _ vp span short long ord one other

/-- For all positive path lengths, defects above the linear threshold occur
only at two adjacent positions in the prescribed interval. -/
theorem uniform_linear (ns : List Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length) :
    let h := fun j => (flats ns j).length
    let exceptional := fun j => (2*ns.length-2)*h j^2<h (j-1)*h (j+1)
    (∀ j, 1≤j → exceptional j → 2≤j ∧ j≤ns.length-2) ∧
    (∀ j k, 1≤j → j≤k → exceptional j → exceptional k → k≤j+1) :=
  ⟨large_range ns pos two,large_near ns pos two⟩

#print axioms large_range
#print axioms large_near
#print axioms uniform_linear
end Paired.Band.Theta.Many
