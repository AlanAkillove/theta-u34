import Inside
namespace Paired

def hasOne (t : Profile) := t.1 = 1 ∨ t.2.1 = 1 ∨ t.2.2.1 = 1 ∨ t.2.2.2 = 1
def hasZero (t : Profile) := t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2.1 = 0 ∨ t.2.2.2 = 0

theorem labelled_vanish (n : Nat) (f : Key → Nat)
    (h : ∀ p, (n = 1 → p.1 = 1 ∨ p.2 = 1) → f p = 0) : labelled n f = 0 := by
  have eq : labelled n f = total (words n) (fun _ => 0) := by
    apply total_congr
    intro w hw
    apply h
    intro hn
    subst n
    rw [mem_words] at hw
    match w with
    | [] => contradiction
    | p::ps =>
      simp at hw
      subst ps
      cases p <;> simp [label, nx, ny]
  rw [eq]
  generalize words n = ws
  induction ws with
  | nil => rfl
  | cons a ws ih => simp [total] at *; exact ih

/-- A singleton label must belong to at least one side. That side
cannot be a boundary cyclic set, since its occupancy is one. -/
theorem boundary_zero (t : Profile) (i j : Nat) (one : hasOne t) :
    phaseCount .boundary t i j = 0 := by
  rcases t with ⟨a,b,c,d⟩
  change a=1 ∨ b=1 ∨ c=1 ∨ d=1 at one
  unfold phaseCount
  apply labelled_vanish
  intro u hu
  apply labelled_vanish
  intro v hv
  apply labelled_vanish
  intro w hw
  apply labelled_vanish
  intro z hz
  let xs := [u.1,v.1,w.1,z.1]
  let ys := [u.2,v.2,w.2,z.2]
  have present : 1 ∈ xs ∨ 1 ∈ ys := by
    simp only [xs,ys,List.mem_cons,List.not_mem_nil]
    grind
  unfold part
  split
  next h =>
    have miss : 0 ∈ xs ∧ 0 ∈ ys := by
      change (if xs.contains 0 && ys.contains 0 then Phase.boundary else
        if xs.contains 0 || ys.contains 0 then .mixed else .inside) = .boundary at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
      grind
    rw [indicator_mul]
    change hit i xs * hit j ys = 0
    rw [Band.missing_hit xs rfl miss.1, Band.missing_hit ys rfl miss.2]
    rcases present with e|e <;> simp [e]
  next => rfl

theorem singleton_of_mixed (t : Profile) (k : Nat) (one : hasOne t)
    (mixed : 0 ≤ phaseGap .mixed t (k+1)) : 0 ≤ localGap t (k+1) := by
  have b : phaseGap .boundary t (k+1) = 0 := by
    simp [phaseGap, boundary_zero t _ _ one]
  rw [split_local, b, Int.add_zero]
  exact Int.add_nonneg (Band.inside_nonneg t k) mixed

#print axioms boundary_zero
#print axioms singleton_of_mixed
end Paired
