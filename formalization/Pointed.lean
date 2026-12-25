import Orbits
namespace Paired.Band

/-- Local condition for the first class missed by Y. -/
def pass (i j : Nat) (q : Key) : Prop :=
  q.1 ≠ 0 ∧ q.2 ≠ 1 ∧ (j < i → q.2 ≠ 0) ∧ (j = i → q.2 = 0)

instance (i j : Nat) (q : Key) : Decidable (pass i j q) := by unfold pass; infer_instance

theorem first_on (u v w z : Key) (full : 0 ∉ xs4 u v w z) :
    firstMiss (u,v,w,z) =
      if u.2 = 0 then 0 else if v.2 = 0 then 1 else if w.2 = 0 then 2 else if z.2 = 0 then 3 else 0 := by
  simp [xs4] at full
  have ax : axes = [0,1,2,3] := rfl
  simp only [firstMiss,ax,List.filter_cons,List.filter_nil,absentX,absentY,entry,
    Bool.or_eq_true,beq_iff_eq]
  by_cases a : u.2 = 0
  · simp [a, List.headD]
  by_cases b : v.2 = 0
  · simp [a,b,Ne.symm full.1,List.headD]
  by_cases c : w.2 = 0
  · simp [a,b,c,Ne.symm full.1,Ne.symm full.2.1,List.headD]
  simp [a,b,c,Ne.symm full.1,Ne.symm full.2.1,Ne.symm full.2.2.1,List.headD]
  by_cases d : z.2=0 <;> simp [d, Ne.symm full.2.2.2]

theorem passes (i : Nat) (u v w z : Key) :
    (firstMiss (u,v,w,z) = i ∧ 0 ∈ ys4 u v w z ∧
      ¬ (0 ∈ xs4 u v w z ∨ 1 ∈ ys4 u v w z)) ↔
    (i < 4 ∧ pass i 0 u ∧ pass i 1 v ∧ pass i 2 w ∧ pass i 3 z) := by
  by_cases h : 0 ∈ xs4 u v w z
  · simp only [h,true_or,not_true_eq_false,and_false,pass]
    simp [xs4] at h
    grind
  rw [first_on u v w z h]
  simp only [xs4,ys4,List.mem_cons,List.not_mem_nil,or_false,pass] at *
  split
  · grind
  split
  · grind
  split
  · grind
  split <;> grind

def point (p : Packet) (i j : Nat) (f : Test) : Test := fun x y =>
  p.read (decide (i<j)) fun q =>
    if pass i j q then f (x+(q.1-1)) (y+(q.2-1)) else 0

theorem read_allow (P : Prop) [Decidable P] (p : Packet) (b : Bool) (f : Key → Int) :
    (if P then p.read b f else 0) = p.read b (fun q => if P then f q else 0) := by
  by_cases h : P
  · simp [h]
  · simp only [if_neg h]; exact (p.linear b).1.symm

theorem point_form (p : Cells) (i : Nat) (hi : i < 4) (f : Test) :
    cell (single i).mask (selected i f) p =
    point p.1 i 0 (point p.2.1 i 1 (point p.2.2.1 i 2 (point p.2.2.2 i 3 f))) 0 0 := by
  unfold cell single tab point
  simp only [read_allow]
  apply congrArg (p.1.read _)
  funext u
  apply congrArg (p.2.1.read _)
  funext v
  apply congrArg (p.2.2.1.read _)
  funext w
  apply congrArg (p.2.2.2.read _)
  funext z
  have e := passes i u v w z
  simp only [hi,true_and] at e
  unfold selected directed leftSide
  have joinIf (P Q : Prop) [Decidable P] [Decidable Q] (v : Int) :
      (if P then (if Q then v else 0) else 0) = if P ∧ Q then v else 0 := by
    by_cases h : P <;> simp [h]
  rw [← ite_not (0 ∈ xs4 u v w z ∨ 1 ∈ ys4 u v w z)]
  simp only [joinIf, xs4,ys4,excess,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.zero_add,Nat.add_zero,Nat.add_assoc] at *
  simp only [e]

#print axioms point_form

end Paired.Band
