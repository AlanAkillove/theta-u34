import Slices
namespace Paired.Band

theorem purse_pos (i j k : Nat) (p q : Packet) : 0 ≤ purse i j k p q :=
  slice_pos _ _ _ fun a => slice_pos _ _ _ fun b => income_pos a b p q k

theorem no_passive_zero (i j k : Nat) (p q : Packet)
    (loss : bothPair k false (.low i) (.low j) p q < 0) :
    0<degree p ∧ 0<degree q := by
  have z (f : Test) : factor (.low 0) f = fun _ _ => 0 := by
    funext x y
    simp [factor,Packet.read,diagonal,line,gate]
  have u : factor p (fun _ _ => 0) = fun _ _ => 0 := by
    funext x y
    simp [factor,gate,none_read]
  rw [ordinary_form] at loss
  have t (a : Packet) (h : ¬0<degree a) : a = .low 0 := by
    cases a with
    | low n => simp [degree] at h; rw [h]
    | high n | inner n => simp [degree] at h <;> omega
  constructor
  · apply Classical.byContradiction
    intro e
    rw [t p e,z] at loss
    contradiction
  · apply Classical.byContradiction
    intro e
    rw [t q e,z,u] at loss
    contradiction

def bill (i j k : Nat) (N : Int) (p q : Packet) :=
  12*purse i j k p q + N*bothPair k false (.low i) (.low j) p q

theorem charge_limit (i j k : Nat) (N : Int) (p q : Packet)
    (ord : i≤j) (hn : 0≤N) (lim : N≤((i:Int)+2)*(j+2))
    (ex : i=0 → j=2 → p.width=0 → q.width=0 → N≤4) : 0 ≤ bill i j k N p q := by
  have pos := purse_pos i j k p q
  unfold bill
  by_cases neg : bothPair k false (.low i) (.low j) p q < 0
  · obtain ⟨_,drop,h⟩ := purse_bound i j k p q ord neg
    have g : N*(p.copies*q.copies) ≤ purse i j k p q := by
      rcases h with h|⟨a,b,c,d,h⟩
      · rw [← Int.mul_assoc] at h
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_right lim (Int.mul_nonneg p.pos q.pos)) h
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (ex b a c d) (Int.mul_nonneg p.pos q.pos)) h
    have e := Int.mul_le_mul_of_nonneg_left drop hn
    rw [Int.mul_left_comm N] at e
    omega
  · have := Int.mul_nonneg hn (Int.le_of_not_gt neg)
    omega

theorem slice_two (f : Packet → Int) :
    takeAt (2,2) f = f (.low 2) + (f (firstInner 2) + f (firstInner 2)) := by
  simp [takeAt,slice,total,packets,core,Core.grow,spill,List.replicate_succ,
    degree,firstInner]

theorem special_share (k : Nat) (q : Packet) :
    0 ≤ takeAt (2,2) (fun p => bill 0 2 k 6 p q) := by
  rw [slice_two]
  have a := charge_limit 0 2 k 8 (.low 2) q (by decide) (by decide) (by decide)
    (by simp [Packet.width])
  have b := charge_limit 0 2 k 4 (firstInner 2) q (by decide) (by decide) (by decide)
    (by simp)
  by_cases g : q.width=0
  case neg =>
    have t := charge_limit 0 2 k 8 (firstInner 2) q (by decide) (by decide) (by decide)
      (by simp [g])
    have := purse_pos 0 2 k (.low 2) q
    have := purse_pos 0 2 k (firstInner 2) q
    unfold bill at *
    omega
  by_cases neg : bothPair k false (.low 0) (.low 2) (firstInner 2) q < 0
  · obtain ⟨_,drop,h⟩ := purse_bound 0 2 k (firstInner 2) q (by decide) neg
    have cost : 32*q.copies ≤ purse 0 2 k (.low 2) q := by
      · have eq : k=q.shift+2 := by
          obtain ⟨x,y,u,v,hx,hy,hu,hv,e⟩ := weaker_side 0 2 k (firstInner 2) q neg
          change x+2*u=0 at hx
          have t : x=0 ∧ y=0 ∧ u=0 ∧ v=0 := by omega
          obtain ⟨rfl,rfl,rfl,rfl⟩ := t
          have w := Int.mul_nonneg (show 0 ≤ (12:Int) by decide) (Int.mul_nonneg (firstInner 2).pos q.pos)
          have z : shortSide 0 2 0 0 ((firstInner 2).shift+q.shift+0+0) k < 0 := by
            apply Int.lt_of_not_ge
            intro t
            have := Int.mul_nonneg w t
            omega
          change three 0 0 0 k (2+1+(1+q.shift+0+0)) (0+1+(1+q.shift+0+0)) +
            three 0 0 0 k (0+1+(1+q.shift+0+0)) (2+1+(1+q.shift+0+0)) < 0 at z
          rw [show 2+1+(1+q.shift+0+0)=0+1+(1+q.shift+0+0)+2 by omega,models_ends] at z
          split at z <;> omega
        have e := slice_one 0 (fun a => slice 2 2 fun b => income a b (.low 2) q k)
          (fun a => slice_pos _ _ _ fun b => income_pos a b _ _ _) (.low 0) (by simp [packets])
        have f := slice_one 2 (fun b => income (.low 0) b (.low 2) q k)
          (fun b => income_pos _ b _ _ _) (.low 2) (by simp [packets])
        apply Int.le_trans _ (Int.le_trans f e)
        rw [income_formula]
        have ev : restored 0 2 0 k q.shift 2 = 1 := by
          unfold restored
          rw [(models_three _ _ _ _).extend_line,if_pos (by omega),
            show (k:Int)+1-↑(q.shift+1:Nat) = ↑(2:Nat) by omega]
          exact Central.receiver
        change 32*q.copies ≤ 4*(2*(4*q.copies))*restored 0 2 q.width k (0+(0+0+q.shift)) 2
        rw [g,Nat.zero_add,Nat.zero_add,ev]
        omega
    change -12*(1*q.copies) ≤ _ at drop
    unfold bill at *
    omega
  · unfold bill at *
    have := purse_pos 0 2 k (.low 2) q
    omega


theorem one_swap (k : Nat) (l : Bool) (a b c d : Packet) :
    onePair k l a b c d = onePair k l a b d c := by
  unfold onePair cell
  simp only [read_exchange d c]
  repeat (apply congrArg (fun h => Packet.read _ h _) <;> funext)
  simp only [raw_eq,entry,raw_formula,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,
    or_comm,or_left_comm]

theorem back_swap (k : Nat) (l : Bool) (a b c d : Axis) :
    edge k l a b c d = edge k l a b d c := by
  unfold edge quad
  simp only [at_ex d c]
  repeat (apply congrArg (takeAt _) <;> funext)
  unfold bothPair
  exact congr (congrArg Int.add (one_swap _ _ _ _ _ _)) (one_swap _ _ _ _ _ _)

theorem front_swap (k : Nat) (l : Bool) (a b c d : Axis) :
    edge k l a b c d = edge k l b a c d := by
  unfold edge quad
  rw [at_ex b a]
  repeat (apply congrArg (takeAt _) <;> funext)
  exact Int.add_comm _ _

theorem funds_pos (k : Nat) (a b c d : Axis) : 0 ≤ funds k a b c d :=
  by
    unfold funds quad
    repeat (apply at_pos; intro _ _)
    exact income_pos _ _ _ _ _

theorem funds12 (k : Nat) (a b c d : Axis) : funds k a b c d = funds k b a c d := by
  unfold funds quad
  rw [at_ex b a]
  repeat (apply congrArg (takeAt _) <;> funext)
  simp only [income]
  rw [consume_comm]

theorem funds23 (k : Nat) (a b c d : Axis) : funds k a b c d = funds k a c b d := by
  unfold funds quad
  simp only [at_ex c b]
  repeat (apply congrArg (takeAt _) <;> funext)
  simp only [income]
  rw [consume_comm _ _ (consume _ (test k))]

theorem funds34 (k : Nat) (a b c d : Axis) : funds k a b c d = funds k a b d c := by
  unfold funds quad
  simp only [at_ex d c]
  repeat (apply congrArg (takeAt _) <;> funext)
  simp only [income]
  rw [consume_comm _ _ (test k)]

theorem collect (k i j : Nat) (c d : Axis) (N : Int) :
    12*funds k (i,i) (j,j) c d + N*edge k false (i,i) (j,j) c d =
    takeAt c (fun p => takeAt d (bill i j k N p)) := by
  rw [edge_tips,if_pos (by exact ⟨rfl,rfl⟩)]
  unfold funds quad
  simp only [at_ex (j,j) c,at_ex (i,i) c,at_ex (j,j) d,at_ex (i,i) d]
  unfold bill purse
  change _ = takeAt c (fun p => takeAt d (fun q => 12*takeAt (i,i) (fun a =>
    takeAt (j,j) (fun b => income a b p q k)) + N*bothPair k false (.low i) (.low j) p q))
  simp only [at_add,at_scale]
  rfl

#print axioms special_share

end Paired.Band
