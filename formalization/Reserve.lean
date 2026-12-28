import Ordinary
namespace Paired.Band

def total {A : Type} (xs : List A) (f : A → Int) := (xs.map f).sum

theorem total_pos {A : Type} (xs : List A) (f : A → Int) (h : ∀ x, 0 ≤ f x) :
    0 ≤ total xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_nonneg (h x) ih

theorem total_one {A : Type} (xs : List A) (f : A → Int) (h : ∀ x, 0 ≤ f x)
    (a : A) (ha : a ∈ xs) : f a ≤ total xs f := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change _ ≤ f x + total xs f
    rcases List.mem_cons.mp ha with e|e
    · subst x; have := total_pos xs f h; omega
    · have := h x; have := ih e; omega

theorem total_repeat {A : Type} (n : Nat) (xs : List A) (f : A → Int) :
    total (List.replicate n xs).flatten f = (n:Int)*total xs f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    unfold total at *
    rw [List.replicate_succ,List.flatten_cons,List.map_append,List.sum_append,ih,
      Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem reserve_step (m : Nat) (f : Core → Int) (pos : ∀ r, 0 ≤ f r) :
    total (core m) (fun r => total r.grow f) + ((m:Int)+1)*total (spill m) f ≤
      total (core (m+1)) f := by
  have h := total_pos (List.replicate (m+2) (spill (m+1))).flatten f pos
  rw [core]
  unfold total at *
  simp only [List.map_append,List.sum_append,sum_flat]
  have t := total_repeat (m+1) (spill m) f
  unfold total at t
  rw [t,Int.natCast_succ]
  omega

def reserve (j : Nat) : Int := if j=2 then 2 else j+2

theorem reserves (j : Nat) (hj : 2 ≤ j) (f : Core → Int) (pos : ∀ r, 0 ≤ f r) :
    reserve j * f ⟨0,j-2⟩ ≤ total (core j) f := by
  obtain ⟨m,rfl⟩ : ∃ m, j=m+2 := ⟨j-2,by omega⟩
  let g := fun r : Core => total r.grow f
  have gp (r : Core) : 0 ≤ g r := total_pos _ _ pos
  have t := reserve_step (m+1) f pos
  have a := total_one (spill (m+1)) f pos ⟨0,m⟩ (by simp [spill])
  have b := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ ((m+1:Nat):Int)+1 by omega)
  change total (core (m+1)) g + _ ≤ _ at t
  cases m with
  | zero =>
    have := total_pos (core (0+1)) g gp
    change 2*f ⟨0,0⟩ ≤ total (core (0+1+1)) f
    omega
  | succ n =>
    have u := reserve_step (n+1) g gp
    have v := total_pos (core (n+1)) (fun r => total r.grow g) (fun r => total_pos _ _ gp)
    have e : f ⟨0,n+1⟩ ≤ g ⟨0,n⟩ := total_one _ f pos _ (by simp [Core.grow])
    have d := total_one (spill (n+1)) g gp ⟨0,n⟩ (by simp [spill])
    have w := Int.mul_le_mul_of_nonneg_left (Int.le_trans e d) (show 0 ≤ ((n+1:Nat):Int)+1 by omega)
    have z := Int.mul_nonneg (Int.natCast_nonneg n) (pos ⟨0,n+1⟩)
    change ((↑(n+1+2:Nat):Int)+2)*f ⟨0,n+1⟩ ≤ total (core (n+1+1+1)) f
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul] at b w t u ⊢
    omega


def slice (a r : Nat) (f : Packet → Int) :=
  total (packets a) (fun p => if degree p = r then f p else 0)

theorem slice_pos (a r : Nat) (f : Packet → Int) (h : ∀ p, 0 ≤ f p) : 0 ≤ slice a r f :=
  total_pos _ _ (by intro p; split; exact h p; exact Int.le_refl _)

theorem slice_one (a : Nat) (f : Packet → Int) (h : ∀ p, 0 ≤ f p)
    (p : Packet) (hp : p ∈ packets a) : f p ≤ slice a (degree p) f := by
  have e := total_one (packets a) (fun q => if degree q=degree p then f q else 0)
    (by intro q; split; exact h q; exact Int.le_refl _) p hp
  rw [if_pos rfl] at e
  exact e

theorem slice_inner (j : Nat) (hj : 2 ≤ j) (f : Packet → Int) (h : ∀ p, 0 ≤ f p) :
    f (.low j) + reserve j * f (firstInner j) ≤ slice j j f := by
  have e := reserves j hj (fun r => if degree (.inner r)=j then f (.inner r) else 0)
    (by intro r; split; exact h _; exact Int.le_refl _)
  rw [if_pos (show degree (.inner ⟨0,j-2⟩) = j by simp [degree]; omega)] at e
  simp only [slice,packets,total,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
    degree,if_pos,Nat.succ_ne_self,if_false,Int.zero_add,firstInner] at e ⊢
  exact Int.add_le_add (Int.le_refl _) e

theorem income_pos (a b c d : Packet) (k : Nat) : 0 ≤ income a b c d k :=
  consume_good _ _ (consume_good _ _ (consume_good _ _ (consume_good _ _ (test_good k)))) 0 1

def purse (i j k : Nat) (p q : Packet) :=
  slice i i fun a => slice j j fun b => income a b p q k

theorem purse_bound (i j k : Nat) (p q : Packet) (ord : i≤j)
    (loss : bothPair k false (.low i) (.low j) p q < 0) :
    i+2≤j ∧ -12*(p.copies*q.copies) ≤ bothPair k false (.low i) (.low j) p q ∧
      (((i:Int)+2)*(((j:Int)+2)*(p.copies*q.copies)) ≤ purse i j k p q ∨
        (j=2 ∧ i=0 ∧ p.width=0 ∧ q.width=0 ∧ 4*(p.copies*q.copies) ≤ purse i j k p q)) := by
  obtain ⟨len,drop,gain⟩ := ordinary_refund i j k p q ord loss
  refine ⟨len,drop,?_⟩
  have h := slice_one i (fun a => slice j j fun b => income a b p q k)
    (fun a => slice_pos _ _ _ (fun b => income_pos a b p q k)) (.low i) (by simp [packets])
  have bh := slice_inner j (by omega) (fun b => income (.low i) b p q k)
    (fun b => income_pos _ b p q k)
  have hh : income (.low i) (.low j) p q k +
      reserve j * income (.low i) (firstInner j) p q k ≤ purse i j k p q := Int.le_trans bh h
  have pos := income_pos (.low i) (.low j) p q k
  have aux := Int.mul_nonneg (show 0 ≤ reserve j by unfold reserve; split <;> omega)
    (income_pos (.low i) (firstInner j) p q k)
  rcases gain with g|⟨w,g⟩
  · left; omega
  have m := Int.mul_le_mul_of_nonneg_left g (show 0 ≤ reserve j by unfold reserve; split <;> omega)
  by_cases two : j=2
  · right
    have z : i=0 := by omega
    subst i
    rw [show reserve j=2 by simp [reserve,two]] at m hh
    simp only [Int.natCast_zero,Int.zero_add] at m
    refine ⟨two,rfl,by omega,by omega,by omega⟩
  · left
    rw [show reserve j=(j:Int)+2 by simp [reserve,two]] at m hh
    rw [Int.mul_left_comm ((i:Int)+2)]
    omega

#print axioms purse_bound

end Paired.Band
