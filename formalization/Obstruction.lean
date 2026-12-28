import DirectEdge
namespace Paired.Band

def bad : Profile := (3,3,3,1)
def debit (t : Profile) : Int := if t=bad then -27 else 0

theorem pick (n i : Nat) (v : Int) :
    total (List.range (n+1)) (fun j => if j=i then v else 0) =
      if i≤n then v else 0 := by
  unfold total
  induction n with
  | zero => simp; split <;> split <;> omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    split <;> split <;> split <;> omega

theorem one_debit (a b c : Nat) :
    weighted (a,b,c,1) (profiles (a,b,c,1)) debit =
      -27*((choose a 3 : Int)*choose b 3*choose c 3) := by
  let m : Profile := (a,b,c,1)
  let v := weight m bad * (-27)
  have e (t : Profile) : weight m t * debit t = if t=bad then v else 0 := by
    unfold debit
    split
    next h => subst t; rfl
    next => simp
  have one (i j k : Nat) :
      total (List.range (1+1)) (fun l => if (i,j,k,l)=bad then v else 0) =
        if i=3 ∧ j=3 ∧ k=3 then v else 0 := by
    simp [total,bad,List.range_succ]
  have two (i j : Nat) :
      total (List.range (c+1)) (fun k => if i=3 ∧ j=3 ∧ k=3 then v else 0) =
        if i=3 ∧ j=3 then (if 3≤c then v else 0) else 0 := by
    by_cases h : i=3 ∧ j=3
    · simp only [h.1,h.2,true_and,if_true,pick]
    · simp [← and_assoc,h,total,sum_zero_map]
  have three (i : Nat) :
      total (List.range (b+1)) (fun j => if i=3 ∧ j=3 then (if 3≤c then v else 0) else 0) =
        if i=3 then (if 3≤b then (if 3≤c then v else 0) else 0) else 0 := by
    by_cases h : i=3
    · simp only [h,true_and,if_true,pick]
    · simp [h,total,sum_zero_map]
  change weighted m (profiles m) debit = _
  simp only [weighted,e]
  have eq : profiles m = profiles (a,b,c,1) := rfl
  rw [eq,profiles]
  simp only [sum_flat,List.map_map,Function.comp_def]
  unfold total at one two three
  simp only [one,two,three]
  rw [show ∀ u, ((List.range (a+1)).map fun i => if i=3 then u else 0).sum =
      if 3≤a then u else (0:Int) from fun u => pick a 3 u]
  have val : v = -27*((choose a 3 : Int)*choose b 3*choose c 3) := by
    simp [v,m,bad,weight,choose_one_eq,Int.mul_comm]
  rw [val]
  split
  · split
    · split
      · rfl
      · simp [choose_zero c 3 (by omega)]
    · simp [choose_zero b 3 (by omega)]
  · simp [choose_zero a 3 (by omega)]


/-- The residue is a binomial sum with nonnegative local contributions
on the support of every direct-edge profile. -/
def residue (a b c : Nat) :=
  weighted (a,b,c,1) (profiles (a,b,c,1)) (fun t => localGap t 2-debit t)

theorem residue_pos (a b c : Nat) : 0 ≤ residue a b c := by
  apply weighted_on_support
  intro t nz
  by_cases e : t=bad
  · subst t
    rw [exceptional_value bad (Or.inr (Or.inr (Or.inr rfl)))]
    simp [debit]
  have ne : ¬ exceptional t := by
    intro u
    rcases u with rfl|rfl|rfl|rfl <;>
      simp [weight,choose_zero 1 3 (by decide),bad] at nz e
  have h := local_clean t 1 (by simp [ne])
  rw [debit,if_neg e,Int.sub_zero]
  exact h

theorem obstruction (a b c : Nat) :
    deltaTwo a b c = residue a b c - 27*((choose a 3 : Int)*choose b 3*choose c 3) := by
  have e := gap_identity (a,b,c,1) 1
  obtain ⟨x,y,z⟩ := low_orders a b c
  simp only [h,Nat.reduceAdd,x,y,z] at e
  unfold residue deltaTwo
  rw [← weighted_sub _ _ (fun t => localGap t 2) debit,one_debit,Int.neg_mul,show (secondCount a b c : Int)^2 = (secondCount a b c : Int)*secondCount a b c by grind]
  omega

theorem two_short (a b c : Nat) (small : min a (min b c)≤2) :
    0 ≤ deltaTwo a b c := by
  rw [obstruction]
  have pos := residue_pos a b c
  rcases show a<3 ∨ b<3 ∨ c<3 by omega with h|h|h <;>
    simp [choose_zero _ _ h,pos]

#print axioms residue_pos
#print axioms obstruction
#print axioms two_short
end Paired.Band
