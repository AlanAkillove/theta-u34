import Share
namespace Paired.Band

def Rated (I E : Int) (a b c d : Axis) :=
  E < 0 → lowAt a ∧ lowAt b ∧ a.2+2 ≤ b.2 ∧ 0<c.2 ∧ 0<d.2 ∧
    0 ≤ 12*I + 4*E ∧
    (0<a.2 → 0 ≤ 12*I + 15*E) ∧
    (0<a.2 → 5≤b.2 → 0 ≤ 12*I + 21*E) ∧
    (b.2≠2 → 0 ≤ 12*I + 8*E) ∧
    (c=(2,2) ∨ d=(2,2) → 0 ≤ 12*I + 6*E)

theorem rated (k : Nat) (a b c d : Axis) (ord : a.2≤b.2) :
    Rated (funds k a b c d) (edge k false a b c d) a b c d := by
  intro loss
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := b
  change r ≤ s at ord
  have e := loss
  rw [edge_tips] at e
  split at e
  next h =>
    change r=i ∧ s=j at h
    obtain ⟨rfl,rfl⟩ := h
    have spec : r+2≤s ∧ 0<c.2 ∧ 0<d.2 := by
      apply Classical.byContradiction
      intro no
      apply Int.not_le.mpr e
      apply at_pos
      intro p hp
      apply at_pos
      intro q hq
      change 0 ≤ bothPair k false (.low r) (.low s) p q
      apply Int.le_of_not_gt
      intro neg
      have t := (purse_bound r s k p q ord neg).1
      have u := no_passive_zero r s k p q neg
      omega
    have bound (N : Int) (hn : 0≤N) (lim : N≤((r:Int)+2)*(s+2))
        (ex : r=0 → s=2 → N≤4) :
        0 ≤ 12*funds k (r,r) (s,s) c d + N*edge k false (r,r) (s,s) c d := by
      rw [collect]
      apply at_pos
      intro p _
      apply at_pos
      exact fun q _ => charge_limit r s k N p q ord hn lim (fun a b _ _ => ex a b)
    have mul (x y : Int) (hx : 0≤x) (hy : 0≤y) (u : x≤(r:Int)+2) (v : y≤(s:Int)+2) :
        x*y≤((r:Int)+2)*(s+2) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right u hy) (Int.mul_le_mul_of_nonneg_left v (by omega))
    have four := bound 4 (by decide) (mul 2 2 (by decide) (by decide) (by omega) (by omega)) (by simp)
    have eight (h : s≠2) := bound 8 (by decide) (mul 2 4 (by decide) (by decide) (by omega) (by omega))
      (by simp [h])
    refine ⟨rfl,rfl,spec.1,spec.2.1,spec.2.2,four,?_,?_,eight,?_⟩
    · intro hr
      change 0<r at hr
      exact bound 15 (by decide) (mul 3 5 (by decide) (by decide) (by omega) (by omega)) (by omega)
    · intro hr hs
      change 0<r at hr
      change 5≤s at hs
      exact bound 21 (by decide) (mul 3 7 (by decide) (by decide) (by omega) (by omega)) (by omega)
    · intro alt
      by_cases t : s=2
      · have u : r=0 := by omega
        subst r s
        rcases alt with rfl|rfl
        · rw [collect,at_ex]
          apply at_pos; intro q _; exact special_share k q
        · rw [funds34,back_swap,collect,at_ex]
          apply at_pos; intro q _; exact special_share k q
      · have := eight t; omega
  next => omega

def Corrected (I E : Int) (a b c d : Axis) :=
  E < 0 → highAt a ∧ highAt b ∧ lowAt c ∧ lowAt d ∧ 0 ≤ I+4*E

theorem correction_value (k i j : Nat) (c d : Axis) :
    edge k true (i,i+1) (j,j+1) c d =
    if c.2=c.1 ∧ d.2=d.1 then bothPair k true (.high i) (.high j) (.low c.1) (.low d.1) else 0 := by
  rw [edge_tips,if_pos (by exact ⟨rfl,rfl⟩)]
  have z (p q : Packet) (e : tipAt p false=none ∨ tipAt q false=none) :
      bothPair k true (.high i) (.high j) p q = 0 := by
    rw [corners]
    rcases e with h|h <;> rw [h] <;> try rfl
    cases tipAt p false <;> rfl
  change takeAt c (fun w => takeAt d (bothPair k true (.high i) (.high j) w)) = _
  rw [at_tip c false]
  · rw [at_tip d false]
    · by_cases hc : c.2=c.1 <;> simp [hc]
    · exact fun p hp => z _ _ (.inr hp)
  · intro p hp
    rw [show bothPair k true (.high i) (.high j) p = fun _ => 0 from funext fun q => z _ _ (.inl hp),at_zero]


theorem select_one (a : Axis) (p : Packet) (m : p ∈ packets a.1) (e : degree p=a.2)
    (f : Packet → Int) (h : ∀ q, 0≤f q) : f p ≤ takeAt a f := by
  unfold takeAt
  rw [← e]
  exact slice_one _ _ h p m

theorem corrected (k : Nat) (a b c d : Axis) (ord : a.2≤b.2) :
    Corrected (funds k a b c d) (edge k true a b c d) a b c d := by
  intro loss
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := b
  change r ≤ s at ord
  have h := loss
  rw [edge_tips] at h
  split at h
  next e =>
    change r=i+1 ∧ s=j+1 at e
    obtain ⟨rfl,rfl⟩ := e
    rw [correction_value] at loss ⊢
    split at loss
    next t =>
      rw [if_pos t]
      refine ⟨rfl,rfl,t.1,t.2,?_⟩
      obtain ⟨m,g,v⟩ := corner_refund k i j c.1 d.1 (by omega) loss
      let p := refund i j c.1 d.1
      have u : income (.high i) p (.low c.1) (.low d.1) k ≤ funds k (i,i+1) (j,j+1) c d := by
        unfold funds quad
        apply Int.le_trans _ (select_one _ (.high i) (by simp [packets]) rfl _ _)
        · apply Int.le_trans _ (select_one _ p m g _ _)
          · apply Int.le_trans _ (select_one c (.low c.1) (by simp [packets]) t.1.symm _ _)
            · apply select_one d (.low d.1) (by simp [packets]) t.2.symm
              intro q; exact income_pos _ _ _ _ _
            · intro q; apply at_pos; intro _ _; exact income_pos _ _ _ _ _
          · intro q; repeat (apply at_pos; intro _ _)
            exact income_pos _ _ _ _ _
        · intro q; repeat (apply at_pos; intro _ _)
          exact income_pos _ _ _ _ _
      exact Int.le_trans v (Int.add_le_add u (Int.le_refl _))
    next => omega
  next => omega

#print axioms rated
#print axioms corrected

end Paired.Band
