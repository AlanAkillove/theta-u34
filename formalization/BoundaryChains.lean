import ChainCoefficients
namespace Central

theorem pair_loss (x y r k : Nat) (degree : x+y+r = 2*k)
    (loss : delta (ends r (pair x y)) k < 0) :
    r = x+y+2 ∧ delta (ends r (pair x y)) k = -1 := by
  have hd : x+y+0+r = 2*k := by omega
  obtain ⟨hr,hk,one,_,_⟩ := central_recovery x y 0 r k 0 0 0 hd loss
  have e := ends_centre x y 0 r k hd
  have hj : 2*(k+1-r) ≤ x+y+0 := by omega
  rw [show (k:Int)-r+1 = ((k+1-r:Nat):Int) by omega,
      show (k:Int)-r = ((k+1-r:Nat):Int)-1 by omega,
      previous_delta _ _ _ _ hj, triple_delta _ _ _ _ hj] at e
  have rise := (rise_iff x y 0 (k+1-r)).mp (by omega)
  exact ⟨by omega, one⟩

/-- When the longest chain is as long as the other three together,
    exactly one central copy occurs. -/
theorem tight (x y z n : Nat) (h : x+y+z=n) :
    delta (extend n (triple x y z)) n = 1 := by
  rw [four_centre _ _ _ _ _ (by omega), Int.sub_self,
      ← Int.natCast_zero, triple_delta _ _ _ _ (by omega),
      first_slope _ _ _ _ (by omega) (by omega) (by omega)]
  rfl

/-- x,y are the lengths after shortening. Each restoration adds two.
    Use the first inner chain at b precisely when neither was shortened. -/
theorem ordinary_recovery (a b x y u v k : Nat)
    (ha : 2 ≤ a) (hab : a ≤ b) (hu : u ≤ 1) (hv : v ≤ 1)
    (degree : x+y+(b-a) = 2*k) (loss : delta (ends (b-a) (pair x y)) k < 0) :
    let m := u+v
    let n := if m = 0 then b-4 else b-2
    let t := a-2+(x+2*u)+(y+2*v)
    let mid := if m = 0 then b-4 else b-3+m
    a+2 ≤ b ∧
    t+n = 2*mid ∧
    1 ≤ delta (extend n (triple (a-2) (x+2*u) (y+2*v))) mid := by
  obtain ⟨he,_⟩ := pair_loss x y (b-a) k degree loss
  dsimp
  refine ⟨by omega, by split <;> omega, ?_⟩
  split
  · rw [tight _ _ _ _ (by omega)]
    exact Int.le_refl _
  · rw [four_centre _ _ _ _ _ (by omega)]
    by_cases h : u+v = 1
    · rw [show ((b-3+(u+v):Nat):Int) - ((b-2:Nat):Int) = (↑(0:Nat):Int) by omega,
          triple_delta _ _ _ _ (by omega), first_slope _ _ _ _ (by omega) (by omega) (by omega)]
      exact Int.le_refl _
    · rw [show ((b-3+(u+v):Nat):Int) - ((b-2:Nat):Int) = (↑(1:Nat):Int) by omega,
          triple_delta _ _ _ _ (by omega), count_formula, stop]
      omega

/-- Correction for the equal-direction part. The second inner chain
at b has a further p^2 shift in the second branch. -/
theorem correction_match (a b c d : Nat)
    (ha : 2 ≤ a) (hab : a ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (loss : (b-a)+(c+d-2)=2 ∨ b-a+2=c+d-2 ∨ b-a=c+d-2+2) :
    let n := if b-a = c+d-2+2 then b-5 else b-1
    (b-a = c+d-2+2 → 6 ≤ b) ∧
    delta (extend n (triple (a-1) (c-2) (d-2))) n = 1 := by
  constructor
  · omega
  · apply tight
    split <;> omega

/-- Central multiplicity of the receiving tuple in the (2,4,4,4) row. -/
theorem receiver : delta (extend 2 (triple 0 2 0)) 2 = 1 :=
  tight 0 2 0 2 rfl

#print axioms receiver
#print axioms correction_match
#print axioms pair_loss
#print axioms tight
#print axioms ordinary_recovery
end Central
