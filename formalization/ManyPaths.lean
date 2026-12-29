import DirectEdge
namespace Paired.Band.Theta.Many

/-- Dual rank on any number of parallel classes. -/
def rk (xs : List Nat) := min (support xs) (xs.length-1)
def admissible (xs : List Nat) := support xs=xs.length ∨ 1 ∉ xs
def mark (j : Nat) (xs : List Nat) : Nat :=
  if (support xs=xs.length ∨ 1 ∉ xs) ∧ xs.sum-rk xs=j then 1 else 0

theorem balance (F : Graph) :
    (holes F).sum + grank F = grank (ground F) + rk (holes F) := by
  have := support_whole F
  have := capacity F
  have := capacity (ground F)
  obtain ⟨a,b,c⟩ := ground_stats F
  have e : (holes F).length=F.length := by simp [holes]
  unfold grank count rk
  omega

theorem edge {F G} (e : insertEdge F G) :
    grank F < grank G ↔ rk (holes G)=rk (holes F) := by
  obtain ⟨a,b,l,r,n,u,v⟩ := edge_stats e
  have g : grank (ground F)=grank (ground G) := by
    have x := ground_stats F
    have y := ground_stats G
    unfold grank count
    omega
  have t := balance F
  have w := balance G
  have d : (holes F).sum=(holes G).sum+1 := by simp [u,v]; omega
  have m : rk (holes G)≤rk (holes F) := by
    rw [u,v]
    cases n <;> simp [rk,support] <;> omega
  omega

theorem flat_support (F : Graph) : flat F ↔ admissible (holes F) := by
  have bound (xs : List Nat) : support xs≤xs.length := List.length_filter_le _ _
  constructor
  · intro h
    by_cases hx : 1 ∈ holes F
    · obtain ⟨l,r,e⟩ := List.append_of_mem hx
      obtain ⟨G,g,w⟩ := lift_edge F l r 0 e
      have u := (edge g).mp (h G g)
      left
      rw [w,e] at u
      have b := bound (l++1::r)
      rw [e]
      simp [rk,support] at u b ⊢
      omega
    · exact Or.inr hx
  · intro h G e
    obtain ⟨_,_,l,r,n,u,v⟩ := edge_stats e
    apply (edge e).mpr
    rw [u,v]
    unfold admissible at h
    rw [u] at h
    cases n <;> simp [rk,support] at h ⊢ <;> omega

def box : List Nat → (List Nat → Nat) → Nat
  | [], f => f []
  | a::as, f => bin a (fun x => box as (fun xs => f (x::xs)))

theorem masks_box (ns : List Nat) (pos : ∀ n ∈ ns, 0<n) (f : List Nat → Nat) :
    Paired.total (masks ns) (fun F => f (holes F))=box ns f := by
  induction ns generalizing f with
  | nil => simp [masks,Paired.total,holes,box]
  | cons n ns ih =>
    simp only [List.forall_mem_cons] at pos
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos.1)
    rw [masks_total,box]
    apply congrArg (bin _)
    funext x
    exact ih pos.2 (fun xs => f (x::xs))

theorem graphic_box (ns : List Nat) (pos : ∀ n ∈ ns, 0<n) (j : Nat) :
    (flats ns j).length=box ns (mark j) := by
  classical
  rw [← masks_box ns pos]
  unfold flats
  induction masks ns with
  | nil => rfl
  | cons F fs ih =>
    have e : corank F=(holes F).sum-rk (holes F) := by
      have := balance F
      unfold corank; omega
    rw [List.filter_cons]
    simp only [Paired.total,List.map_cons,List.sum_cons] at ih ⊢
    rw [← ih,flat_support,e]
    unfold mark admissible
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> simp [h,Nat.add_comm]

#print axioms flat_support
#print axioms graphic_box
end Paired.Band.Theta.Many
