import Six
namespace Paired.Band

theorem six12 (k : Nat) (l : Bool) (a b c d : Axis) :
    six k l a b c d = six k l b a c d := by
  unfold six
  rw [front_swap k l a b,back_swap k l c d]
  ac_rfl

theorem six23 (k : Nat) (l : Bool) (a b c d : Axis) :
    six k l a b c d = six k l a c b d := by
  unfold six
  rw [front_swap k l b c,back_swap k l a d]
  ac_rfl

theorem six34 (k : Nat) (l : Bool) (a b c d : Axis) :
    six k l a b c d = six k l a b d c := by
  unfold six
  rw [front_swap k l c d,back_swap k l a b]
  ac_rfl

theorem ledger12 (k : Nat) (a b c d : Axis) :
    ledger k a b c d ↔ ledger k b a c d := by
  unfold ledger
  rw [funds12,six12,six12 k true a b,and_left_comm (a:=0<a.2) (b:=0<b.2)]

theorem ledger23 (k : Nat) (a b c d : Axis) :
    ledger k a b c d ↔ ledger k a c b d := by
  unfold ledger
  rw [funds23,six23,six23 k true a b,and_left_comm (a:=0<b.2) (b:=0<c.2)]

theorem ledger34 (k : Nat) (a b c d : Axis) :
    ledger k a b c d ↔ ledger k a b d c := by
  unfold ledger
  rw [funds34,six34,six34 k true a b c,and_comm (a:=0<c.2) (b:=0<d.2)]

/-- Insert the last coordinate into an ordered prefix. -/
theorem all_ledger (k : Nat) (a b c d : Axis) : ledger k a b c d := by
  have three (p q r s : Axis) (pq : p.2≤q.2) (qr : q.2≤r.2) : ledger k p q r s := by
    by_cases rs : r.2≤s.2
    · exact sorted_ledger _ _ _ _ _ pq qr rs
    rw [ledger34]
    by_cases qs : q.2≤s.2
    · exact sorted_ledger _ _ _ _ _ pq qs (by omega)
    rw [ledger23]
    by_cases ps : p.2≤s.2
    · exact sorted_ledger _ _ _ _ _ ps (by omega) qr
    rw [ledger12]
    exact sorted_ledger _ _ _ _ _ (by omega) pq qr
  have two (p q r : Axis) (pq : p.2≤q.2) : ledger k p q r d := by
    by_cases qr : q.2≤r.2
    · exact three _ _ _ _ pq qr
    rw [ledger23]
    by_cases pr : p.2≤r.2
    · exact three _ _ _ _ pr (by omega)
    rw [ledger12]
    exact three _ _ _ _ (by omega) pq
  by_cases ab : a.2≤b.2
  · exact two _ _ _ ab
  rw [ledger12]
  exact two _ _ _ (by omega)

#print axioms all_ledger

end Paired.Band
