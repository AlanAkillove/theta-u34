import Init

/- The Pieri index for the first two chains is i. The second join
   uses j-i contractions, with overall length a+b+c-2*j.
   All lengths and indices here are arbitrary natural numbers. -/
namespace Central

def admissible (a b c j i : Nat) : Prop :=
  i ≤ a ∧ i ≤ b ∧ i ≤ j ∧ j-i ≤ c ∧ j-i ≤ a+b-2*i

/-- Exclusive upper endpoint, to avoid a signed index at empty intervals. -/
def stop (a b j : Nat) : Nat :=
  min (j+1) (min (a+1) (min (b+1) (a+b+1-j)))

def paths (a b c j : Nat) : List Nat :=
  List.range' (j-c) (stop a b j - (j-c))

theorem mem_paths (a b c j i : Nat) :
    i ∈ paths a b c j ↔ admissible a b c j i := by
  simp only [paths, List.mem_range'_1, admissible, stop]
  omega

theorem distinct_paths (a b c j : Nat) : (paths a b c j).Nodup := by
  exact List.nodup_range' 1

def count (a b c j : Nat) := (paths a b c j).length

theorem count_formula (a b c j : Nat) :
    count a b c j = stop a b j - (j-c) := by
  simp [count, paths]

def before (a b c : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => count a b c j

theorem first_slope (a b c j : Nat) (ha : j ≤ a) (hb : j ≤ b) (hc : j ≤ c) :
    count a b c j = j+1 := by
  rw [count_formula, stop]
  omega

/-- Beyond the initial rise at least one endpoint prevents further growth. -/
theorem rise_iff (a b c j : Nat) :
    before a b c j < count a b c j ↔ j ≤ a ∧ j ≤ b ∧ j ≤ c := by
  cases j with
  | zero => simp [before, first_slope]
  | succ j =>
    simp only [before, count_formula, stop]
    omega

theorem loss_and_recovery (a b c j : Nat)
    (loss : before a b c j < count a b c j)
    (u v w : Nat) :
    count a b c j = before a b c j + 1 ∧
    count (a+u) (b+v) (c+w) j = j+1 := by
  obtain ⟨ha,hb,hc⟩ := (rise_iff a b c j).mp loss
  constructor
  · rw [first_slope a b c j ha hb hc]
    cases j with
    | zero => rfl
    | succ j =>
      rw [before, first_slope a b c j (by omega) (by omega) (by omega)]
  · apply first_slope <;> omega

/-- Central loss for three passive chains of lengths a,b,c against M_r.
    j is the contraction index for length r-2. Restoring the passive
    lengths also restores the endpoint target length. -/
theorem mixed_charge (a b c j r u v w : Nat)
    (degree : a+b+c+2 = r + 2*j) (hr : 2 ≤ r)
    (loss : before a b c j < count a b c j) :
    let D := count (a+u) (b+v) (c+w) j
    count a b c j = before a b c j + 1 ∧
    D = j+1 ∧
    (a+u)+(b+v)+(c+w) - 2*j = r+u+v+w-2 ∧
    (D = 1 → (a+u)+(b+v)+(c+w) = r+u+v+w-2) := by
  obtain ⟨h1,h2⟩ := loss_and_recovery a b c j loss u v w
  dsimp
  omega

#print axioms mixed_charge
#print axioms mem_paths
#print axioms distinct_paths
#print axioms rise_iff
#print axioms loss_and_recovery
end Central
