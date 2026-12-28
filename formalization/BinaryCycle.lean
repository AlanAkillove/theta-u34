import GraphicRank
namespace Paired.Band
namespace Theta

def lastBit (b : Bool) : List Bool → Bool
  | [] => b
  | c::cs => lastBit c cs

def leftDegree (S : Graph) := (S.map fun p => p.1.toNat).sum
def rightDegree (S : Graph) := (S.map fun p => (lastBit p.1 p.2).toNat).sum
def internalEven (S : Graph) := ∀ p ∈ S, linked p.1 p.2

/-- Binary column independence of the vertex-edge incidence matrix:
the only submask even at every vertex is empty. -/
def independent (F : Graph) := ∀ S, within S F → internalEven S →
    leftDegree S % 2=0 → rightDegree S % 2=0 → count S=0

theorem path_data (b : Bool) (xs : List Bool) (h : linked b xs) :
    lastBit b xs=b ∧ gaps xs=(if b then 0 else xs.length) := by
  induction xs generalizing b with
  | nil => cases b <;> exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨rfl,e⟩ := h
    cases b <;> simp [lastBit,gaps,ih _ e,Nat.add_comm]

theorem even_stats (S : Graph) (h : internalEven S) :
    leftDegree S=rightDegree S ∧ (count S=0 ↔ leftDegree S=0) := by
  induction S with
  | nil => simp [count,holes,size,leftDegree,rightDegree]
  | cons p ps ih =>
    have u := h p (by simp)
    have v := ih (fun q e => h q (by simp [e]))
    have w := capacity ps
    obtain ⟨b,bs⟩ := p
    obtain ⟨l,g⟩ := path_data b bs u
    cases b <;> simp [count,size,holes,missing,gaps,len,leftDegree,rightDegree,l,g] at v w ⊢ <;> omega

theorem to_flow {S F : Graph} (h : within S F) (e : internalEven S) : flow F (leftDegree S) := by
  induction S generalizing F with
  | nil => cases F; exact .nil; contradiction
  | cons p ps ih =>
    cases F with
    | nil => contradiction
    | cons q qs =>
      have r := ih h.2 (fun z w => e z (by simp [w]))
      have u := e p (by simp)
      obtain ⟨b,bs⟩ := p
      cases b
      · simpa [leftDegree] using flow.skip q r
      · simpa [leftDegree,Nat.add_comm] using flow.use (p:=q) ⟨bs,u,h.1⟩ r

theorem from_flow {F : Graph} {n : Nat} (e : flow F n) :
    ∃ S, within S F ∧ internalEven S ∧ leftDegree S=n := by
  induction e with
  | nil => exact ⟨[],trivial,by simp [internalEven],rfl⟩
  | skip p _ ih =>
    obtain ⟨S,a,b,c⟩ := ih
    have off (xs : List Bool) : sub (List.replicate xs.length false) xs := by
      induction xs <;> simp_all only [List.length_nil,List.replicate_zero,sub,List.length_cons,
        List.replicate_succ,Bool.false_eq_true,false_implies,true_and]
    let q : Path := (false,List.replicate p.2.length false)
    refine ⟨q::S,⟨by simp [part,q,sub,off],a⟩,?_,?_⟩
    · simp [internalEven,q,internal] at b ⊢; exact b
    · simp [leftDegree,q] at c ⊢; exact c
  | use h _ ih =>
    obtain ⟨S,a,b,c⟩ := ih
    obtain ⟨xs,u,v⟩ := h
    refine ⟨(true,xs)::S,⟨v,a⟩,?_,?_⟩
    · simpa [internalEven,u] using b
    · simp [leftDegree] at c ⊢; omega

theorem independent_iff (F : Graph) : independent F ↔ forest F := by
  constructor
  · intro h n e m
    obtain ⟨S,a,b,rfl⟩ := from_flow e
    obtain ⟨t,u⟩ := even_stats S b
    exact u.mp (h S a b m (by rw [← t]; exact m))
  · intro h S a b m _
    exact (even_stats S b).2.mpr (h _ (to_flow a b) m)

theorem incidence_rank (F : Graph) :
    (∀ S, within S F → independent S → count S≤grank F) ∧
    ∃ S, within S F ∧ independent S ∧ count S=grank F := by
  simp only [independent_iff]
  exact rank_spec F

#print axioms incidence_rank
end Theta
end Paired.Band
