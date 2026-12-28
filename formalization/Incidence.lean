import Theorem
namespace Paired.Band
namespace Theta

/-- A path has a first edge, followed by any number of edges.
A bit records membership of that labelled edge in the restriction. -/
abbrev Path := Bool × List Bool
abbrev Graph := List Path

def gaps : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 0 else 1) + gaps bs

def missing (p : Path) := gaps (p.1::p.2)
def len (p : Path) := p.2.length+1
def intact (p : Path) : Nat := if missing p=0 then 1 else 0
def holes (F : Graph) := F.map missing
def size (F : Graph) := (F.map len).sum
def count (F : Graph) := size F - (holes F).sum
def whole (F : Graph) := (F.map intact).sum

def sub : List Bool → List Bool → Prop
  | [],[] => True
  | x::xs,y::ys => (x=true → y=true) ∧ sub xs ys
  | _,_ => False

def part (p q : Path) := sub (p.1::p.2) (q.1::q.2)
def within : Graph → Graph → Prop
  | [],[] => True
  | p::ps,q::qs => part p q ∧ within ps qs
  | _,_ => False

/-- At an internal vertex the two incident bits must agree over F₂. -/
def linked (b : Bool) : List Bool → Prop
  | [] => True
  | c::cs => b=c ∧ linked c cs

theorem internal (b : Bool) (xs : List Bool) :
    linked b xs ↔ xs=List.replicate xs.length b := by
  induction xs generalizing b with
  | nil => simp [linked]
  | cons c cs ih => simp [linked,ih,List.replicate_succ]; grind

theorem full_sub (xs : List Bool) :
    sub (List.replicate xs.length true) xs ↔ gaps xs=0 := by
  induction xs with
  | nil => simp [sub,gaps]
  | cons b bs ih => cases b <;> simp [sub,gaps,List.replicate_succ,ih]

/-- A nonzero path in an incidence dependency meets each terminal once. -/
def live (p : Path) := ∃ xs, linked true xs ∧ part (true,xs) p

theorem sub_stats (xs ys : List Bool) (h : sub xs ys) :
    xs.length=ys.length ∧ gaps ys≤gaps xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [sub,gaps]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨e,t⟩ := h
      obtain ⟨l,g⟩ := ih _ t
      cases x <;> cases y <;> simp [gaps,l] at e ⊢ <;> omega

theorem live_iff (p : Path) : live p ↔ missing p=0 := by
  obtain ⟨b,bs⟩ := p
  rw [missing,← full_sub]
  constructor
  · rintro ⟨xs,h,t⟩
    change sub (true::xs) (b::bs) at t
    have e := (sub_stats _ _ t).1
    rw [← e,List.length_cons,List.replicate_succ,← (internal _ _).mp h]
    exact t
  · intro h
    exact ⟨List.replicate bs.length true,by simp [internal],by simpa [part,List.replicate_succ] using h⟩

/-- Count active terminal incidences after imposing all internal equations.
The other paths carry zero. Both terminal equations are the same parity check. -/
inductive flow : Graph → Nat → Prop
  | nil : flow [] 0
  | skip {F n} (p : Path) : flow F n → flow (p::F) n
  | use {F n p} : live p → flow F n → flow (p::F) (n+1)

def forest (F : Graph) := ∀ n, flow F n → n%2=0 → n=0

theorem whole_cons (p : Path) (F : Graph) : whole (p::F)=intact p+whole F := by
  simp [whole]

theorem flow_bound {F n} (h : flow F n) : n≤whole F := by
  induction h with
  | nil => exact Nat.le_refl _
  | skip p _ ih => rw [whole_cons]; omega
  | use h _ ih => rw [whole_cons,intact,if_pos ((live_iff _).mp h)]; omega

theorem realize (F : Graph) (n : Nat) (h : n≤whole F) : flow F n := by
  induction F generalizing n with
  | nil => have : n=0 := Nat.eq_zero_of_le_zero h; subst n; exact .nil
  | cons p ps ih =>
    rw [whole_cons,intact] at h
    by_cases e : n≤whole ps
    · exact .skip _ (ih _ e)
    split at h
    next hp =>
      cases n with
      | zero => omega
      | succ m => exact .use ((live_iff p).mpr hp) (ih m (by omega))
    next => omega

theorem forest_iff (F : Graph) : forest F ↔ whole F≤1 := by
  constructor
  · intro h
    by_cases b : 2≤whole F
    · have := h 2 (realize F 2 b) rfl; omega
    · omega
  · intro b n f e; have := flow_bound f; omega

#print axioms forest_iff
end Theta

end Paired.Band
