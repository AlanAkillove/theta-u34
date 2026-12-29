import PathWitness
namespace Paired.Band.Theta.Many

/-- L bounds the total moving length in units of n. The constant is deliberately
coarse. It is independent of n and of the distribution among the moving paths. -/
def cost (r L : Nat) (ms : List Nat) :=
  (4^r*((L+1)^(2*r-2)*2^ms.sum))^2

theorem compare (r n L M a b c S : Nat)
    (lo : n^(2*r+3)≤4^(r+3)*a)
    (hi : n^(2*(r+3))≤4^(r+3)*c)
    (mid : b≤((L+1)*n)^(2*(r+3)-2)*S)
    (large : M*(4^(r+3)*((L+1)^(2*(r+3)-2)*S))^2<n) :
    M*b^2<a*c := by
  let k := 2*(r+3)-2
  have hn : 0<n := by omega
  have h := Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos (n:=2*k) hn)
  have e : 2*r+3+2*(r+3)=2*k+1 := by unfold k; omega
  have y := Nat.mul_le_mul lo hi
  rw [← Nat.pow_add,e,Nat.pow_succ,Nat.mul_comm (n^(2*k))] at y
  have z := Nat.lt_of_lt_of_le h y
  have g := Nat.pow_le_pow_left mid 2
  rw [Nat.mul_pow (L+1),Nat.mul_right_comm] at g
  have w := Nat.mul_le_mul_left (4^(r+3)*4^(r+3)*M) g
  rw [Nat.mul_pow (4^(r+3)),Nat.pow_two (4^(r+3)),Nat.mul_comm 2 k,Nat.pow_mul] at z
  apply Nat.lt_of_mul_lt_mul_left (a:=4^(r+3)*4^(r+3))
  unfold k at *
  grind

/-- Uniform quantitative failure at corank r-1 for r growing paths and
a nonempty fixed list. No equality or fixed ratio among the growing paths. -/
theorem forced (ns ms : List Nat) (n L M : Nat) (hr : 3≤ns.length)
    (fixed : 0<ms.length) (pos : ∀ m ∈ ms, 0<m)
    (hn : 2≤n) (big : ∀ m ∈ ns, n≤m) (small : ns.sum≤L*n)
    (large : M*cost ns.length L ms<n) :
    M*(flats (ns++ms) (ns.length-1)).length^2 <
      (flats (ns++ms) (ns.length-2)).length*(flats (ns++ms) ns.length).length := by
  have allpos : ∀ m ∈ ns++ms, 0<m := by
    intro m h
    rcases List.mem_append.mp h with a|a
    · exact Nat.lt_of_lt_of_le (by omega) (big m a)
    · exact pos m a
  rw [graphic_box _ allpos,graphic_box _ allpos,graphic_box _ allpos]
  let r := ns.length-3
  have eq : ns.length=r+3 := by unfold r; omega
  have lo := below ns ms n r eq hn big pos
  have hi := above ns ms n fixed hn big pos
  have mid := upper ns ms (ns.length-1) (2*ns.length-2) (by omega)
  have budget := Nat.le_trans mid (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (show ns.sum+1≤(L+1)*n by rw [Nat.add_mul]; omega) _))
  unfold cost at large
  rw [eq] at lo hi budget large ⊢
  rw [show r+3-2=r+1 by omega]
  exact compare r n L M _ _ _ _ lo hi budget large

def scale (as : List Nat) (n : Nat) := as.map (fun a => a*n)

theorem eventual (as ms : List Nat) (M : Nat) (hr : 3≤as.length)
    (fixed : 0<ms.length) (pos : ∀ m ∈ ms, 0<m) (speeds : ∀ a ∈ as, 0<a) :
    ∃ N : Nat, ∀ n : Nat, N≤n →
      let ns := scale as n ++ ms
      M*(flats ns (as.length-1)).length^2 <
        (flats ns (as.length-2)).length*(flats ns as.length).length := by
  refine ⟨M*cost as.length as.sum ms+2,?_⟩
  intro n hn
  have e : (scale as n).length=as.length := by simp [scale]
  have a : ∀ m ∈ scale as n, n≤m := by
    intro m h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    simpa using Nat.mul_le_mul_right n (show 1≤v from speeds v hv)
  have b : (scale as n).sum=as.sum*n := by
    clear e a hn hr speeds
    induction as with
    | nil => simp [scale]
    | cons i l ih => simp [scale,Nat.add_mul] at ih ⊢; exact ih
  simpa only [e] using forced (scale as n) ms n as.sum M (by omega) fixed pos
    (by omega) a (by omega) (by rw [e]; omega)

#print axioms forced
#print axioms eventual
end Paired.Band.Theta.Many
