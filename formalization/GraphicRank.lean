import Incidence
namespace Paired.Band
namespace Theta

theorem sub_self (xs : List Bool) : sub xs xs := by induction xs <;> simp_all [sub]

theorem part_stats {p q : Path} (h : part p q) :
    len p=len q ∧ missing q≤missing p ∧ missing q+intact q≤missing p+intact p := by
  obtain ⟨l,g⟩ := sub_stats _ _ h
  change missing q≤missing p at g
  refine ⟨l,g,?_⟩
  unfold intact
  split <;> split <;> omega

theorem restriction {F G : Graph} (h : within F G) :
    size F=size G ∧ (holes G).sum≤(holes F).sum ∧
    (holes G).sum+whole G≤(holes F).sum+whole F := by
  induction F generalizing G with
  | nil => cases G <;> simp_all [within]
  | cons p ps ih =>
    cases G with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨a,b⟩ := h
      have x := part_stats a
      have y := ih b
      simp only [size,holes,List.map_cons,List.sum_cons,whole_cons] at y ⊢
      omega

theorem cut (p : Path) (e : missing p=0) :
    ∃ q, part q p ∧ missing q=1 := by
  obtain ⟨b,bs⟩ := p
  refine ⟨(false,bs),by simp [part,sub,sub_self],?_⟩
  simp [missing,gaps] at e ⊢
  omega

/-- Retain at most s complete paths. Breaking an additional path costs
exactly one edge, regardless of its length. -/
theorem prune (F : Graph) (s : Nat) :
    ∃ G, within G F ∧ whole G≤s ∧ (holes G).sum=(holes F).sum+(whole F-s) := by
  induction F generalizing s with
  | nil => exact ⟨[],trivial,Nat.zero_le _,by simp [whole,holes]⟩
  | cons p ps ih =>
    have aux (q : Path) (subp : part q p) (b : intact q≤s)
        (t : missing q=missing p+(intact p-s)) (u : intact q=min s (intact p)) :
        ∃ G, within G (p::ps) ∧ whole G≤s ∧
          (holes G).sum=(holes (p::ps)).sum+(whole (p::ps)-s) := by
      obtain ⟨gs,h,w,e⟩ := ih (s-intact q)
      refine ⟨q::gs,⟨subp,h⟩,by rw [whole_cons]; omega,?_⟩
      simp only [holes,List.map_cons,List.sum_cons,whole_cons] at e ⊢
      omega
    by_cases b : intact p≤s
    · exact aux p (sub_self _) b (by omega) (by omega)
    · unfold intact at b
      split at b
      next e =>
        obtain ⟨q,hq,g⟩ := cut p e
        apply aux q hq <;> simp [intact,e,g] <;> omega
      next => omega

def grank (F : Graph) := count F - (whole F-1)

theorem gap_le (xs : List Bool) : gaps xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b bs ih => rw [gaps,List.length_cons]; split <;> omega

theorem capacity (F : Graph) : (holes F).sum+whole F≤size F := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have g : missing p≤len p := gap_le _
    have l : 0<len p := Nat.succ_pos _
    simp only [holes,size,List.map_cons,List.sum_cons,whole_cons,intact] at ih ⊢
    split <;> omega

/-- Graphic rank is the maximum cardinality of a forest in the restriction. -/
theorem rank_spec (F : Graph) :
    (∀ G, within G F → forest G → count G ≤ grank F) ∧
    ∃ G, within G F ∧ forest G ∧ count G = grank F := by
  constructor
  · intro G h e
    have := restriction h
    rw [forest_iff] at e
    unfold grank count
    omega
  · obtain ⟨G,h,w,e⟩ := prune F 1
    refine ⟨G,h,(forest_iff G).mpr w,?_⟩
    have := restriction h
    unfold grank count
    omega

#print axioms rank_spec
end Theta
end Paired.Band
