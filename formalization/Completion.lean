import Transfers
namespace Paired.Band.Theta.Many

theorem fill_bin (n : Nat) (hn : 0<n) (f g : Nat → Nat) (h : f 1=0)
    (a : ∀ x, x≠1 → f x≤g (max x 1)) : bin n f≤bin n g := by
  let w := fun i x : Nat => (if x=i then 1 else 0)*g 1
  have b (i : Nat) : bin n (w i)=choose n i*g 1 := by unfold w; rw [bin_mul,bin_point]
  have c : bin n f + bin n (w 1)≤bin n g + bin n (w 0) := by
    rw [← bin_add,← bin_add]
    apply bin_mono
    intro x
    by_cases t : x=1
    · subst x; simp [w,h]
    have u := a x t
    by_cases z : x=0
    · subst x; simp [w] at *; omega
    rw [Nat.max_eq_left (by omega)] at u
    simp [w,t,z,u]
  rw [b,b,choose_one_eq,choose,Nat.one_mul] at c
  have := Nat.mul_le_mul_right (g 1) hn
  omega

theorem fill_box (ns : List Nat) (pos : ∀ n ∈ ns, 0<n) (f g : List Nat → Nat)
    (zero : ∀ xs, 1 ∈ xs → f xs=0) (h : ∀ xs, f xs≤g (fill xs)) :
    box ns f≤box ns g := by
  induction ns generalizing f g with
  | nil => exact h []
  | cons n ns ih =>
    rw [box,box]
    simp only [List.forall_mem_cons] at pos
    apply fill_bin n pos.1
    · have e : (fun xs => f (1::xs))=(fun _ => 0) := by
        funext xs; exact zero _ (by simp)
      rw [e,constant_box,Nat.mul_zero]
    · intro x _
      apply ih pos.2
      · intro xs hx; exact zero _ (by simp [hx])
      · intro xs; exact h (x::xs)

theorem plus_support (l r : List Nat) (x : Nat) :
    support (l++(x+1)::r) = support l+support r+1 := by
  simp [support,Nat.add_assoc]

theorem mark_up (l r : List Nat) (x j : Nat) (hx : 0<x) :
    mark j (l++x::r) ≤ mark (j+1) (l++(x+1)::r) := by
  have a := basic l
  have b := basic r
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
  simp only [mark,rk,plus_support,List.length_append,List.length_cons,List.sum_append,
    List.sum_cons,List.mem_append,List.mem_cons]
  split <;> split <;> grind

theorem add_missing (l r : List Nat) (j : Nat) :
    mark j (l++0::r) ≤ mark (j+1) (fill l++1::fill r) := by
  have h : support (l++0::r)<(l++0::r).length := by
    have u := basic l
    have v := basic r
    simp [support] at u v ⊢; omega
  have e := fill_step _ h
  rw [show fill (l++0::r)=fill l++1::fill r by simp [fill]] at e
  unfold admissible at e
  unfold mark
  split <;> split <;> grind

theorem missing_single (l r : List Nat) (j : Nat) (h : 1 ∈ l ∨ 1 ∈ r) :
    mark j (l++0::r)=0 := by
  have u := basic l
  have v := basic r
  simp [mark,support] at u v ⊢
  grind

theorem completion_le (ns : List Nat) (pos : ∀ n ∈ ns, 0<n) (j : Nat) :
    box ns (scan (incoming (mark j)) []) ≤ box ns (fun xs => xs.sum*mark (j+1) xs) := by
  have e : (fun xs : List Nat => xs.sum*mark (j+1) xs)=scan (target (mark (j+1))) [] := by
    funext xs; simp [target_sum]
  rw [e]
  apply integrated (incoming (mark j)) (target (mark (j+1))) [] ns pos
  intro ls rs hp x
  unfold incoming target
  simp only [scale_box]
  cases x with
  | zero => simp
  | succ x =>
    apply Nat.mul_le_mul_left
    cases x with
    | zero =>
      simp only [List.forall_mem_append] at hp
      apply fill_box ls hp.1
      · intro l hl
        have a : (fun r => mark j (l++(1-1)::r))=(fun _ => 0) := by
          funext r; exact missing_single _ _ _ (.inl hl)
        rw [a,constant_box,Nat.mul_zero]
      · intro l
        apply fill_box rs hp.2
        · intro r hr; exact missing_single _ _ _ (.inr hr)
        · intro r; exact add_missing _ _ _
    | succ x =>
      apply box_mono
      intro l _
      apply box_mono
      intro r _
      exact mark_up l r (x+1) j (by omega)

#print axioms completion_le
end Paired.Band.Theta.Many
