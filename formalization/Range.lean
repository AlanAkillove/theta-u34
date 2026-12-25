import RowSupport
namespace Paired.Band

/-- Bounds on the two occupancies of one covered class. -/
def covers (n : Nat) (p : Key) :=
  n ≤ p.1+p.2 ∧ p.1 ≤ n ∧ p.2 ≤ n

theorem over_zero (a b c d : Nat) (f : Obs)
    (h : ∀ u v w z, covers a u → covers b v → covers c w → covers d z →
      f u v w z = 0) : over a b c d f = 0 := by
  have lim (n : Nat) (w : List Part) (hw : w ∈ words n) : covers n (label w) := by
    have := sizes w
    rw [mem_words] at hw
    simp only [covers,label]
    omega
  unfold over sumZ
  apply map_vanish
  intro u hu
  apply map_vanish
  intro v hv
  apply map_vanish
  intro w hw
  apply map_vanish
  intro z hz
  exact h _ _ _ _ (lim a _ hu) (lim b _ hv) (lim c _ hw) (lim d _ hz)

theorem no_off (a b c d k : Nat)
    (bad : ∀ u v w z, covers a u → covers b v → covers c w → covers d z →
      hasDefect [u.1,v.1,w.1,z.1] k → hasDefect [u.2,v.2,w.2,z.2] (k+2) → False) :
    0 ≤ localGap (a,b,c,d) (k+1) := by
  have z : (block (a,b,c,d) k (k+2) : Int) = 0 := by
    have e (t : Nat) (f : Key → Nat) :
        (labelled t f : Int) = sumZ t (fun p => f p) := by
      unfold labelled total sumZ
      generalize words t = ws
      induction ws <;> simp_all
    simp only [block_eq_labelled,labelledBlock,e]
    apply over_zero
    intro u v w z hu hv hw hz
    have ne : indicator k (k+2) u v w z ≠ 1 :=
      fun h => (indicator_spec _ _ _ _ _ _ |>.mp h).elim (bad u v w z hu hv hw hz)
    unfold indicator at *
    split <;> simp_all
  simp [localGap,z]

theorem below (a b c d k : Nat) (h : 2*(k+1)+6 < a+b+c+d) :
    0 ≤ localGap (a,b,c,d) (k+1) := by
  apply no_off
  intro u v w z hu hv hw hz x y
  have hx := x.2
  have hy := y.2
  simp only [rank,List.sum_cons,List.sum_nil] at hx hy
  unfold covers at *
  omega

theorem null_zero (xs : List Nat) (len : xs.length = 4) (h : hasDefect xs 0) :
    xs.sum = 0 := by
  have b := size_split xs
  have e := h.2
  have c := (cyclic_iff xs).mp h.1
  unfold rank at e
  have le : support xs ≤ xs.length := List.length_filter_le _ _
  have one : 1 ∉ xs := c.resolve_left (by omega)
  have empty : excess xs = 0 := by omega
  suffices ∀ ys : List Nat, 1 ∉ ys → excess ys = 0 → ys.sum = 0 from this xs one empty
  intro ys
  induction ys with
  | nil => simp
  | cons a ys ih =>
    simp only [List.mem_cons,List.sum_cons]
    intro hn he
    have r : a-1 + excess ys = 0 := he
    have na : 1 ≠ a := fun e => hn (Or.inl e)
    rw [ih (fun e => hn (Or.inr e)) (by omega)]
    omega

theorem index_one (a b c d : Nat) (h : large (a,b,c,d)) :
    0 ≤ localGap (a,b,c,d) 1 := by
  apply no_off a b c d 0
  intro u v w z hu hv hw hz x y
  have hx := null_zero _ rfl x
  have hy := y.2
  simp only [rank,List.sum_cons,List.sum_nil] at hx hy
  simp only [large,covers] at *
  omega


/-- A boundary set is supported on at most three classes. -/
def ceiling (a b c d : Nat) :=
  (a-1)+(b-1)+(c-1)+(d-1) - min (min (a-1) (b-1)) (min (c-1) (d-1))

theorem supported (a b c d i x y w z : Nat)
    (ha : x ≤ a) (hb : y ≤ b) (hc : w ≤ c) (hd : z ≤ d)
    (hi : hasDefect [x,y,w,z] i) (top : ceiling a b c d < i) :
    0 ∉ [x,y,w,z] := by
  intro miss
  have h : hit i [x,y,w,z] = 1 := by
    simp only [hit,beq_iff_eq,defect_spec,hi.1,hi.2,and_self,if_true]
  rw [missing_hit _ rfl miss] at h
  have e : excess [x,y,w,z] = i := by split at h <;> simp_all
  simp only [List.mem_cons,List.not_mem_nil,excess,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil] at e miss
  unfold ceiling at top
  rcases miss with h|h|h|h|h <;> omega

theorem high_phase (a b c d k : Nat) (top : ceiling a b c d < k)
    (ph : Phase) (hp : ph ≠ .inside) : 0 ≤ phaseGap ph (a,b,c,d) (k+1) := by
  have e : (phaseCount ph (a,b,c,d) k (k+2) : Int) = 0 := by
    have lift (t : Nat) (f : Key → Nat) :
        (labelled t f : Int) = sumZ t (fun p => f p) := by
      unfold labelled total sumZ
      generalize words t = ws
      induction ws <;> simp_all
    simp only [phaseCount,lift]
    apply over_zero
    intro u v w z hu hv hw hz
    by_cases h : indicator k (k+2) u v w z = 1
    · obtain ⟨x,y⟩ := (indicator_spec _ _ _ _ _ _).mp h
      have mx := supported a b c d k _ _ _ _ hu.2.1 hv.2.1 hw.2.1 hz.2.1 x top
      have my := supported a b c d (k+2) _ _ _ _ hu.2.2 hv.2.2 hw.2.2 hz.2.2 y (by omega)
      have eq : phase u v w z = .inside := by
        simp only [phase,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem]
        simp only [mx,my,false_and,false_or,if_false]
      simp [part,eq,Ne.symm hp]
    · have z0 : indicator k (k+2) u v w z = 0 := by
        unfold indicator at h ⊢
        split <;> simp_all only [if_true, not_true_eq_false]
      simp [part,z0]
  simp [phaseGap,e]

theorem high (a b c d k : Nat) (top : ceiling a b c d < k) :
    0 ≤ localGap (a,b,c,d) (k+1) := by
  rw [split_local]
  exact Int.add_nonneg (Int.add_nonneg (inside_nonneg _ _)
    (high_phase a b c d k top .mixed (by decide)))
    (high_phase a b c d k top .boundary (by decide))

#print axioms below
#print axioms index_one
#print axioms high

end Paired.Band
