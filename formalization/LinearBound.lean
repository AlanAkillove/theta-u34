import HighCorank
namespace Paired.Band.Theta.Many

/-- A weight between L/(d+1) and 2L/(d+1), rounded upwards. -/
def ticket (L d : Nat) := (L-1)/(d+1)+1

theorem ticket_bounds (L d : Nat) (hd : d+1≤L) :
    1≤ticket L d ∧ L≤(d+1)*ticket L d ∧ (d+1)*ticket L d≤2*L ∧ ticket L d≤L := by
  have h := Nat.div_add_mod (L-1) (d+1)
  have z := Nat.mod_lt (L-1) (show 0<d+1 by omega)
  have := Nat.div_le_self (L-1) (d+1)
  constructor
  · exact Nat.succ_le_succ (Nat.zero_le _)
  unfold ticket
  rw [Nat.mul_add,Nat.mul_one]
  omega

def weight (s : Nat) (xs : List Nat) := ticket (2*s-2) (s-1-rk xs)
def weighted (s j : Nat) (xs : List Nat) := weight s xs*mark j xs

theorem pay (xs : List Nat) (s j : Nat) (len : xs.length=s)
    (two : 2≤s) (high : s-1≤j) (hj : mark (j+1) xs=1) :
    j+s-1≤removable (thresholdOf xs) xs*weight s xs := by
  have a := retained xs 1
  have b := retained xs 2
  have := basic xs
  unfold mark at hj
  split at hj
  next h =>
    let d := s-1-rk xs
    have e : d+1+(j-(s-1))≤removable (thresholdOf xs) xs := by
      simp only [Nat.reduceAdd] at a b
      unfold thresholdOf d rk at *
      split <;> omega
    have w := ticket_bounds (2*s-2) d (by unfold d; omega)
    have p := Nat.mul_le_mul_right (weight s xs) e
    rw [Nat.add_mul] at p
    have q := Nat.mul_le_mul_left (j-(s-1)) w.1
    unfold weight at *
    unfold d at *
    omega
  next => contradiction

theorem deletion_cost (xs : List Nat) (s j E : Nat) (len : xs.length=s)
    (two : 2≤s) (avail : j+s≤E) (high : s-1≤j) :
    E*weighted s j xs ≤ xs.sum*weighted s j xs+
      ((E-(j+s-2))*(2*s-2))*mark j xs := by
  unfold weighted
  by_cases z : mark j xs=0
  · simp [z]
  have h : xs.sum=j+rk xs := by
    unfold mark at z
    split at z <;> omega
  let d := s-1-rk xs
  have w := ticket_bounds (2*s-2) d (by unfold d; omega)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have e : E=xs.sum+(E-(j+s))+(d+1) := by unfold d; unfold rk at *; omega
  have g : E-(j+s-2)=(E-(j+s))+2 := by omega
  conv => lhs; rw [e,Nat.add_mul,Nat.add_mul]
  rw [g,Nat.add_mul (E-(j+s)) 2]
  have a := Nat.mul_le_mul_left (E-(j+s)) w.2.2.2
  unfold weight
  unfold d at *
  omega

def weightedDel (s j : Nat) : Charge := fun a x b =>
  (if thresholdOf (a++x::b)≤x then x else 0)*weighted s (j+1) (a++x::b)

theorem weighted_sum (l r : List Nat) (s j : Nat) :
    scan (weightedDel s j) l r =
    removable (thresholdOf (l++r)) r*weighted s (j+1) (l++r) := by
  induction r generalizing l with
  | nil => simp [scan,removable]
  | cons x r ih => simp [scan,weightedDel,removable,ih,Nat.add_mul]

theorem charged (xs : List Nat) (s j : Nat) (len : xs.length=s)
    (two : 2≤s) (high : s-1≤j) :
    (j+s-1)*mark (j+1) xs≤scan (incoming (weighted s j)) [] xs := by
  apply Nat.le_trans (m:=scan (weightedDel s j) [] xs)
  · rw [weighted_sum,List.nil_append,weighted,← Nat.mul_assoc]
    by_cases e : mark (j+1) xs=1
    · exact Nat.mul_le_mul_right _ (pay xs s j len two high e)
    have z : mark (j+1) xs=0 := by unfold mark at *; split <;> grind
    simp [z]
  · apply scan_le
    intro a x b _
    unfold weightedDel incoming weighted
    split
    next hx =>
      by_cases h : mark (j+1) (a++x::b)=1
      · rw [can_remove a b x j hx h,h]
        have x2 : 2≤x := by unfold thresholdOf at hx; split at hx <;> omega
        have e : rk (a++x::b)=rk (a++(x-1)::b) := by
          obtain ⟨k,hk⟩ : ∃ k, x=k+2 := ⟨x-2,by omega⟩
          subst x
          simp [rk,plus_support]
        unfold weight
        rw [e]; exact Nat.le_refl _
      · have z : mark (j+1) (a++x::b)=0 := by unfold mark at *; split <;> grind
        simp [z]
    next => simp

theorem weighted_step (ns : List Nat) (j : Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length)
    (high : ns.length-1≤j) (avail : j+ns.length≤ns.sum) :
    (j+ns.length-1)*(flats ns (j+1)).length ≤
      (ns.sum-(j+ns.length-2))*(2*ns.length-2)*(flats ns j).length := by
  rw [graphic_box _ pos,graphic_box _ pos]
  have a := box_mono ns (f:=fun xs => (j+ns.length-1)*mark (j+1) xs)
    (g:=scan (incoming (weighted ns.length j)) [])
    (fun xs eq => charged xs ns.length j eq two high)
  have b := box_mono ns (f:=fun xs => ns.sum*weighted ns.length j xs)
    (g:=fun xs => xs.sum*weighted ns.length j xs+
      ((ns.sum-(j+ns.length-2))*(2*ns.length-2))*mark j xs)
    (fun xs eq => deletion_cost xs ns.length j ns.sum eq two avail high)
  rw [scale_box] at a
  rw [scale_box,box_add,scale_box ns ((ns.sum-(j+ns.length-2))*(2*ns.length-2))] at b
  rw [← mass] at b
  exact Nat.le_trans a (Nat.le_of_add_le_add_left b)

theorem high_linear (ns : List Nat) (j : Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length)
    (high : ns.length-1≤j) :
    let h := fun k => (flats ns k).length
    h (j-1)*h (j+1) ≤ (2*ns.length-2)*h j^2 := by
  dsimp only
  by_cases z : (flats ns (j+1)).length=0
  · simp [z]
  have avail := available ns j two z
  have a := lower_step ns j pos two (by omega)
  have b := weighted_step ns j pos two high avail
  have c := Nat.mul_le_mul a b
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (show 0<ns.sum-(j+ns.length-2) by omega)
      (show 0<j+ns.length-1 by omega))
  rw [Nat.pow_two]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using c

#print axioms weighted_step
#print axioms high_linear
end Paired.Band.Theta.Many
