import Allocation

namespace Central

/-- Data after the common subdivision. A passive position has no term.
An active position has exactly one candidate, even when its sign is positive. -/
structure Candidate where
  a : Nat
  b : Nat
  c : Nat
  r : Nat
  k : Nat
  u : Nat
  v : Nat
  w : Nat
  factor : Nat

def Candidate.slope (t : Candidate) : Int :=
  delta (ends t.r (triple t.a t.b t.c)) t.k

structure Slot where
  width : Nat
  term : Option Candidate

def Slot.valid (S W D : Nat) (s : Slot) : Prop :=
  ∀ t, s.term = some t →
    t.a+t.b+t.c+t.r = 2*t.k ∧
    s.width = t.r+t.u+t.v+t.w-2 ∧ 0 < s.width ∧
    S = s.width+(t.a+t.u)+(t.b+t.v)+(t.c+t.w) ∧
    W = (s.width+2)*t.factor ∧
    delta (extend s.width (triple (t.a+t.u) (t.b+t.v) (t.c+t.w)))
      ((t.k+t.u+t.v+t.w-1:Nat):Int) = (D:Int)

def Slot.value (s : Slot) : Int :=
  match s.term with
  | none => 0
  | some t => (t.factor:Int) * t.slope

def Slot.debit (s : Slot) : List Charge :=
  match s.term with
  | none => []
  | some t => if t.slope < 0 then [⟨s.width,t.factor⟩] else []

theorem slot_bound (S W D : Nat) (s : Slot) (h : s.valid S W D) :
    s.debit.length ≤ 1 ∧ widths s.debit ≤ s.width ∧
    (∀ z ∈ s.debit, Realizes S W D z) ∧
    0 ≤ s.value + (costs s.debit : Int) := by
  cases he : s.term with
  | none => simp [Slot.debit, Slot.value, he, widths, costs]
  | some t =>
    obtain ⟨deg,eq,pos,total,wt,rest⟩ := h t he
    by_cases neg : t.slope < 0
    · have one : t.slope = -1 :=
        (central_recovery t.a t.b t.c t.r t.k t.u t.v t.w deg neg).2.2.1
      have witness : Realizes S W D ⟨s.width,t.factor⟩ :=
        ⟨t.a,t.b,t.c,t.r,t.k,t.u,t.v,t.w,deg,neg,eq,pos,total,wt,rest⟩
      simp [Slot.debit, Slot.value, he, widths, costs, witness, one]
      omega
    · have nn := Int.mul_nonneg (Int.natCast_nonneg t.factor) (show 0 ≤ t.slope by omega)
      simp [Slot.debit, Slot.value, he, neg, widths, costs, nn]

def debitList (xs : List Slot) := xs.flatMap Slot.debit
def spanSum (xs : List Slot) := (xs.map Slot.width).sum
def signedSum (xs : List Slot) := (xs.map Slot.value).sum

theorem collect_slots (S W D : Nat) (xs : List Slot)
    (h : ∀ s ∈ xs, s.valid S W D) :
    (debitList xs).length ≤ xs.length ∧ widths (debitList xs) ≤ spanSum xs ∧
    (∀ z ∈ debitList xs, Realizes S W D z) ∧
    0 ≤ signedSum xs + (costs (debitList xs) : Int) := by
  induction xs with
  | nil => simp [debitList, widths, costs, spanSum, signedSum]
  | cons s xs ih =>
    obtain ⟨a,b,c,d⟩ := slot_bound S W D s (h s (by simp))
    obtain ⟨e,f,g,i⟩ := ih (fun t ht => h t (by simp [ht]))
    rw [show debitList (s::xs) = s.debit ++ debitList xs by simp [debitList]]
    refine ⟨?_,?_,?_,?_⟩
    · rw [List.length_append, List.length_cons]
      omega
    · simp only [widths, spanSum, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons] at b f ⊢
      omega
    · intro z hz
      exact (List.mem_append.mp hz).elim (c z) (g z)
    · simp only [costs, signedSum, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, Int.natCast_add] at d i ⊢
      omega

/-- The actual signed mixed contribution in the e=0 case.
No assumptions on the number, widths or signs of losses are needed. -/
theorem mixed_signed (xs : List Slot) (W D : Nat) (four : xs.length = 4)
    (h : ∀ s ∈ xs, s.valid (spanSum xs) W D) :
    0 ≤ 3*signedSum xs + 2*((W*D:Nat):Int) := by
  obtain ⟨n,sub,realized,lower⟩ := collect_slots _ _ _ xs h
  have bound := realized_budget _ _ _ _ (by omega : (debitList xs).length ≤ 4) sub realized
  omega

#print axioms slot_bound
#print axioms collect_slots
#print axioms mixed_signed
end Central
