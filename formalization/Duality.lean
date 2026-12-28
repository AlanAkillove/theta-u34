import GraphicRank
namespace Paired.Band
namespace Theta

def ground (F : Graph) : Graph :=
  F.map fun p => (true,List.replicate p.2.length true)

theorem gaps_true (n : Nat) : gaps (List.replicate n true)=0 := by
  induction n <;> simp_all [List.replicate_succ,gaps]

theorem ground_stats (F : Graph) :
    size (ground F)=size F ∧ whole (ground F)=F.length ∧ (holes (ground F)).sum=0 := by
  induction F with
  | nil => simp [size,whole,ground,holes]
  | cons p ps ih =>
    rw [show ground (p::ps)=(true,List.replicate p.2.length true)::ground ps by simp [ground],whole_cons]
    simp only [size,len,holes,List.map_cons,List.sum_cons,List.length_cons,List.length_replicate,
      intact,missing,gaps,gaps_true] at ih ⊢
    simp [ih,Nat.add_comm]

theorem support_whole (F : Graph) : support (holes F)+whole F=F.length := by
  induction F with
  | nil => rfl
  | cons p ps ih =>
    rw [whole_cons,List.length_cons]
    by_cases e : missing p=0 <;>
      simp [support,holes,intact,e] at ih ⊢ <;> omega

def dualRank (F : Graph) := (holes F).sum + grank F - grank (ground F)
def corank (F : Graph) := grank (ground F) - grank F

theorem rank_balance (F : Graph) (h : F.length=4) :
    (holes F).sum + grank F = grank (ground F) + rank (holes F) := by
  have := support_whole F
  have := capacity F
  have := capacity (ground F)
  obtain ⟨a,b,c⟩ := ground_stats F
  unfold grank count rank
  omega

theorem dual_formula (F : Graph) (h : F.length=4) :
    dualRank F = rank (holes F) ∧ corank F = (holes F).sum - rank (holes F) := by
  have := rank_balance F h
  unfold dualRank corank
  omega

/-- Switch one absent labelled edge on, retaining its position. -/
inductive insertBit : List Bool → List Bool → Prop
  | first (xs) : insertBit (false::xs) (true::xs)
  | later {xs ys} (b) : insertBit xs ys → insertBit (b::xs) (b::ys)

def extendPath (p q : Path) := insertBit (p.1::p.2) (q.1::q.2)

theorem insert_stats {xs ys} (h : insertBit xs ys) :
    xs.length=ys.length ∧ gaps xs=gaps ys+1 := by
  induction h <;> simp_all [gaps,Nat.add_comm,Nat.add_left_comm]

theorem can_insert (xs : List Bool) (h : 0<gaps xs) : ∃ ys, insertBit xs ys := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    cases b with
    | false => exact ⟨_,.first _⟩
    | true =>
      obtain ⟨ys,e⟩ := ih (by simpa [gaps] using h)
      exact ⟨_,.later _ e⟩

theorem lift_path (p : Path) (h : 0<missing p) : ∃ q, extendPath p q := by
  obtain ⟨ys,e⟩ := can_insert _ h
  cases ys with
  | nil => have := (insert_stats e).1; simp at this
  | cons b bs => exact ⟨(b,bs),e⟩

inductive insertEdge : Graph → Graph → Prop
  | first {p q ps} : extendPath p q → insertEdge (p::ps) (q::ps)
  | later {ps qs} (p) : insertEdge ps qs → insertEdge (p::ps) (p::qs)

theorem edge_stats {F G} (e : insertEdge F G) :
    F.length=G.length ∧ size F=size G ∧ ∃ l r n,
      holes F=l++(n+1)::r ∧ holes G=l++n::r := by
  induction e with
  | @first p q ps h =>
    obtain ⟨u,v⟩ := insert_stats h
    change missing p=missing q+1 at v
    change len p=len q at u
    exact ⟨rfl,by simp [size,u],[],holes ps,missing q,by simp [holes,v],rfl⟩
  | later p h ih =>
    obtain ⟨a,b,l,r,n,u,v⟩ := ih
    refine ⟨by simp [a],?_,missing p::l,r,n,?_,?_⟩ <;>
      simp [size,holes] at b u v ⊢ <;> simp [b,u,v]

theorem lift_edge (F : Graph) (l r : List Nat) (n : Nat) (e : holes F=l++(n+1)::r) :
    ∃ G, insertEdge F G ∧ holes G=l++n::r := by
  induction F generalizing l with
  | nil => simp [holes] at e
  | cons p ps ih =>
    change missing p::holes ps=_ at e
    cases l with
    | nil =>
      obtain ⟨u,v⟩ := List.cons.inj e
      obtain ⟨q,h⟩ := lift_path p (by omega)
      have g : missing p=missing q+1 := (insert_stats h).2
      exact ⟨q::ps,.first h,congr (congrArg List.cons (show missing q=n by omega)) v⟩
    | cons a l =>
      obtain ⟨u,v⟩ := List.cons.inj e
      obtain ⟨G,h,w⟩ := ih l v
      exact ⟨p::G,.later p h,congr (congrArg List.cons u) w⟩

def flat (F : Graph) := ∀ G, insertEdge F G → grank F < grank G

theorem edge_balance {F G} (h : F.length=4) (e : insertEdge F G) :
    grank F < grank G ↔ rank (holes G)=rank (holes F) := by
  obtain ⟨a,b,l,r,n,u,v⟩ := edge_stats e
  have g : grank (ground F)=grank (ground G) := by
    have x := ground_stats F
    have y := ground_stats G
    unfold grank count
    omega
  have t := rank_balance F h
  have w := rank_balance G (a.symm.trans h)
  have d : (holes F).sum=(holes G).sum+1 := by
    rw [u,v,List.sum_append,List.sum_append,List.sum_cons,List.sum_cons]
    omega
  have m : rank (holes G)≤rank (holes F) := by
    rw [u,v]
    cases n <;> simp [rank,support] <;> omega
  omega

theorem flat_iff (F : Graph) (h : F.length=4) : flat F ↔ cyclic (holes F) := by
  constructor
  · intro f l r n u
    obtain ⟨G,e,v⟩ := lift_edge F l r n u
    rw [← v]
    exact (edge_balance h e).mp (f G e)
  · intro c G e
    obtain ⟨_,_,l,r,n,u,v⟩ := edge_stats e
    apply (edge_balance h e).mpr
    rw [v]
    exact c l r n u

theorem flat_corank (F : Graph) (h : F.length=4) (j : Nat) :
    flat F ∧ corank F=j ↔ defect (holes F)=some j := by
  rw [defect_spec,flat_iff F h,(dual_formula F h).2]

#print axioms dual_formula
#print axioms flat_corank

end Theta
end Paired.Band
