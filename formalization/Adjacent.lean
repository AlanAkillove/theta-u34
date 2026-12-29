import MarkedPath
namespace Paired.Band.Theta.Many

theorem marked_compare (r n K M a b c S : Nat) (hn : 0<n)
    (lo : (K*n)^(2*r+3)*n≤4^(r+3)*a)
    (hi : (K*n)^(2*(r+3))≤4^(r+3)*c)
    (mid : b≤((r+5)*(K*n))^(2*(r+3)-2)*(2*n*S))
    (large : M*(4^(r+3)*((r+5)^(2*(r+3)-2)*(2*S)))^2<K) :
    M*b^2<a*c := by
  let k := 2*(r+3)-2
  have hk : 0<K := by omega
  have h := Nat.mul_lt_mul_of_pos_right large
    (Nat.mul_pos (Nat.pow_pos (n:=2*k) (Nat.mul_pos hk hn)) (Nat.pow_pos (n:=2) hn))
  have e : 2*r+3+2*(r+3)=2*k+1 := by unfold k; omega
  have y := Nat.mul_le_mul lo hi
  rw [Nat.mul_right_comm,← Nat.pow_add,e,Nat.pow_succ] at y
  have g := Nat.pow_le_pow_left mid 2
  rw [Nat.mul_pow (r+5),Nat.mul_right_comm] at g
  have w := Nat.mul_le_mul_left (4^(r+3)*4^(r+3)*M) g
  rw [Nat.mul_pow (4^(r+3)),Nat.pow_two (4^(r+3)),Nat.mul_comm 2 k,Nat.pow_mul] at h
  apply Nat.lt_of_mul_lt_mul_left (a:=4^(r+3)*4^(r+3))
  rw [Nat.mul_comm 2 k,Nat.pow_mul] at y
  clear lo hi mid large hk hn e g
  unfold k at *
  grind

def ratio (r M : Nat) (ms : List Nat) :=
  M*(4^(r+3)*((r+5)^(2*(r+3)-2)*(2*2^ms.sum)))^2+1

theorem first_loss_for (r n M K : Nat) (ms : List Nat) (pos : ∀ m ∈ ms, 0<m) (hn : 2≤n)
    (bound : ratio r M ms≤K) :
    let ns := List.replicate (r+3) (K*n) ++ n::ms
    M*(flats ns (r+2)).length^2 < (flats ns (r+1)).length*(flats ns (r+3)).length := by
  let as := List.replicate (r+3) (K*n)
  have hk : 0<K := by unfold ratio at bound; omega
  have hx : n≤K*n := by simpa using Nat.mul_le_mul_right n hk
  have len : as.length=r+3 := by simp [as]
  have big : ∀ m ∈ as, K*n≤m := by intro m h; simp [as] at h; omega
  have tail : ∀ m ∈ n::ms, 0<m := by rw [List.forall_mem_cons]; exact ⟨by omega,pos⟩
  have good : ∀ m ∈ as++n::ms, 0<m := by
    intro m h
    rcases List.mem_append.mp h with t|t
    · have := big m t; omega
    · exact tail m t
  have lo := marked_lower as ms (K*n) n r len (by omega) big pos
  have hi := above as (n::ms) (K*n) (by simp) (by omega) big tail
  have b := marked_upper as ms n
  dsimp only at b
  rw [len] at lo hi b
  have size : as.sum+n+1≤(r+5)*(K*n) := by
    simp only [as,List.sum_replicate_nat]
    rw [show r+5=r+3+2 by omega,Nat.add_mul (r+3)]
    omega
  have mid := Nat.le_trans b (Nat.mul_le_mul (Nat.pow_le_pow_left size _)
    (Nat.mul_le_mul_right _ (show n+1≤2*n by omega)))
  rw [show 2*(r+3-1)=2*(r+3)-2 by omega] at mid
  dsimp only
  rw [graphic_box _ good,graphic_box _ good,graphic_box _ good]
  exact marked_compare r n K M _ _ _ _ (by omega) lo hi mid (by unfold ratio at bound; omega)

theorem first_loss (r n M : Nat) (ms : List Nat) (pos : ∀ m ∈ ms, 0<m) (hn : 2≤n) :
    let K := ratio r M ms
    let ns := List.replicate (r+3) (K*n) ++ n::ms
    M*(flats ns (r+2)).length^2 < (flats ns (r+1)).length*(flats ns (r+3)).length :=
  first_loss_for r n M _ ms pos hn (Nat.le_refl _)

#print axioms first_loss
end Paired.Band.Theta.Many
