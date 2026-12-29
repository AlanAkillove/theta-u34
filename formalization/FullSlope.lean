import TwoProducts
import HighCorank
namespace Paired.Band.Theta.Many

theorem same_box (ns : List Nat) {f g : List Nat → Nat}
    (h : ∀ xs : List Nat, xs.length=ns.length → f xs=g xs) : box ns f=box ns g :=
  Nat.le_antisymm (box_mono ns fun xs e => Nat.le_of_eq (h xs e))
    (box_mono ns fun xs e => Nat.le_of_eq (h xs e).symm)

/-- Below the first possible overlap, full and proper support are two products. -/
theorem two_layers (ns : List Nat) (j : Nat) (pos : ∀ n ∈ ns, 0<n) (low : j<ns.length) :
    (flats ns j).length=Prow ns j+shift (Arow ns) j := by
  have e : shift (Arow ns) j=box ns (fun xs => shift (term occupied xs) j) := by
    cases j with
    | zero =>
      have z := scale_box ns 0 (fun _ => 0)
      simpa [shift] using z.symm
    | succ => rfl
  rw [graphic_box _ pos,e]
  change box ns (mark j)=box ns (fun xs => term noSingle xs j)+_
  rw [← box_add]
  apply same_box
  intro xs l
  have := size_split xs
  have := basic xs
  rw [shift_term]
  simp only [mark,term,full_support,singles,rk]
  by_cases a : support xs=xs.length
  · have z : xs.sum-(xs.length-1)=excess xs+1 := by omega
    have u : 1∉xs → excess xs≠j := fun h => by have := (basic xs).2.2 h; omega
    simp [a,z,show ¬(1∉xs ∧ excess xs=j) by grind]
  · simp [a,show xs.sum-min (support xs) (xs.length-1)=excess xs by omega]

def allAt (j : Nat) (xs : List Nat) := term occupied xs j

theorem strip (l r : List Nat) (j x : Nat) :
    incoming (allAt j) l x r =
    (if 2≤x then x else 0)*allAt (j+1) (l++x::r) := by
  cases x with
  | zero => simp [incoming]
  | succ x =>
    cases x with
    | zero => simp [incoming,allAt,term,occupied]
    | succ x =>
      simp only [incoming,allAt,term,List.all_append,List.all_cons,excess,List.map_append,
        List.map_cons,List.sum_append,List.sum_cons,occupied,Nat.add_sub_cancel]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      congr 1
      split <;> split <;> grind

theorem incoming_full (l r : List Nat) (j : Nat) :
    scan (incoming (allAt j)) l r = removable 2 r*allAt (j+1) (l++r) := by
  induction r generalizing l with
  | nil => simp [scan,removable]
  | cons x r ih => simp [scan,strip,ih,removable,Nat.add_mul]

theorem budget_full (xs : List Nat) :
    excess xs≤removable 2 xs ∧ removable 2 xs≤2*excess xs := by
  induction xs with
  | nil => simp [excess,removable]
  | cons x xs ih =>
    simp only [excess,removable,List.map_cons,List.sum_cons] at *
    split <;> omega

theorem slopes (ns : List Nat) (i : Nat) :
    (i+1)*Arow ns (i+1)≤(ns.sum-(ns.length+i))*Arow ns i ∧
    (ns.sum-(ns.length+i))*Arow ns i≤(2*(i+1))*Arow ns (i+1) := by
  have e := mass ns (allAt i)
  have eq : box ns (fun xs => xs.sum*allAt i xs)=(ns.length+i)*box ns (allAt i) := by
    rw [← scale_box]
    apply same_box
    intro xs l
    have := size_split xs
    simp only [allAt,term,full_support]
    split
    · rw [show xs.sum=ns.length+i by omega]
    · simp
  rw [eq] at e
  have costs (xs : List Nat) :
      (i+1)*allAt (i+1) xs ≤ scan (incoming (allAt i)) [] xs ∧
      scan (incoming (allAt i)) [] xs ≤ 2*(i+1)*allAt (i+1) xs := by
    rw [incoming_full,List.nil_append]
    have := budget_full xs
    unfold allAt term
    split <;> simp <;> omega
  have a := box_mono ns (f:=fun xs => (i+1)*allAt (i+1) xs)
    (g:=scan (incoming (allAt i)) []) fun xs _ => (costs xs).1
  have b := box_mono ns (g:=fun xs => 2*(i+1)*allAt (i+1) xs)
    (f:=scan (incoming (allAt i)) []) fun xs _ => (costs xs).2
  rw [scale_box] at a b
  change (i+1)*box ns (allAt (i+1))≤(ns.sum-(ns.length+i))*box ns (allAt i) ∧
    (ns.sum-(ns.length+i))*box ns (allAt i)≤2*(i+1)*box ns (allAt (i+1))
  rw [Nat.sub_mul]
  omega

#print axioms two_layers
#print axioms slopes
end Paired.Band.Theta.Many
