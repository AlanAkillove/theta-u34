import CentralPaths

namespace Central
/- In total degree d the index i denotes y^i z^(d-i).
   Indices are signed so that endpoint cancellations need no padding cases. -/
abbrev Row := Int → Int
def delta (f : Row) (i : Int) := f i - f (i-1)
def chain (n : Nat) (i : Int) : Int := if 0 ≤ i ∧ i ≤ n then 1 else 0

/-- Multiplication by the complete chain C_n, adding one monomial at a time. -/
def extend : Nat → Row → Row
  | 0, f => f
  | n+1, f => fun i => extend n f i + f (i-(n:Int)-1)

def ends (n : Nat) (f : Row) (i : Int) := f i + f (i-n)
def symmetric (d : Nat) (f : Row) := ∀ i, f (d-i) = f i

theorem telescope (n : Nat) (f : Row) (i : Int) :
    delta (extend n f) i = f i - f (i-n-1) := by
  induction n with
  | zero => simp [delta, extend]
  | succ n ih =>
    unfold delta at *
    simp only [extend, Int.natCast_add, Int.natCast_one]
    rw [show i-1-(n:Int)-1 = i-((n:Int)+1)-1 by omega]
    omega

theorem extend_symmetric (n d : Nat) (f : Row) (hf : symmetric d f) :
    symmetric (d+n) (extend n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro i
    have e := telescope n f i
    unfold delta at e
    simp only [extend]
    rw [show ((d+(n+1):Nat):Int)-i = ((d+n:Nat):Int)-(i-1) by omega, ih]
    rw [show ((d+n:Nat):Int)-(i-1)-(n:Int)-1 = (d:Int)-i by omega, hf]
    omega

def pair (a b : Nat) := extend b (chain a)
def triple (a b c : Nat) := extend c (pair a b)

theorem triple_sym (a b c : Nat) : symmetric (a+b+c) (triple a b c) := by
  apply extend_symmetric
  apply extend_symmetric
  intro i
  unfold chain
  split <;> split <;> omega

theorem pair_formula (a b : Nat) (i : Int) :
    pair a b i = max 0 (min (i+1) (min ((a:Int)+1) (min ((b:Int)+1) (a+b+1-i)))) := by
  induction b with
  | zero => simp only [pair, extend, chain]; split <;> omega
  | succ b ih =>
    unfold pair at *
    simp only [extend, ih]
    unfold chain
    split <;> omega

theorem triple_delta (a b c j : Nat) (hj : 2*j ≤ a+b+c) :
    delta (triple a b c) j = count a b c j := by
  rw [triple, telescope, pair_formula, pair_formula, count_formula, stop]
  omega

theorem four_centre (a b c r k : Nat) (degree : a+b+c+r = 2*k) :
    delta (extend r (triple a b c)) k = delta (triple a b c) ((k:Int)-r) := by
  have sym := triple_sym a b c ((k:Int)-r)
  rw [show ((a+b+c:Nat):Int)-((k:Int)-r) = k by omega] at sym
  rw [telescope, sym]
  rfl

theorem ends_centre (a b c r k : Nat) (degree : a+b+c+r = 2*k) :
    delta (ends r (triple a b c)) k =
      delta (triple a b c) ((k:Int)-r) - delta (triple a b c) ((k:Int)-r+1) := by
  have sym := triple_sym a b c ((k:Int)-r)
  have sym' := triple_sym a b c ((k:Int)-r+1)
  rw [show ((a+b+c:Nat):Int)-((k:Int)-r) = k by omega] at sym
  rw [show ((a+b+c:Nat):Int)-((k:Int)-r+1) = (k:Int)-1 by omega] at sym'
  simp only [delta, ends]
  rw [show (k:Int)-1-r = (k:Int)-r-1 by omega, sym, sym',
      show (k:Int)-r+1-1 = (k:Int)-r by omega]
  omega

theorem triple_negative_index (a b c : Nat) (i : Int) (hi : i < 0) :
    delta (triple a b c) i = 0 := by
  rw [triple, telescope, pair_formula, pair_formula]
  omega

theorem previous_delta (a b c j : Nat) (hj : 2*j ≤ a+b+c) :
    delta (triple a b c) ((j:Int)-1) = before a b c j := by
  cases j with
  | zero => exact triple_negative_index a b c _ (by omega)
  | succ j =>
    rw [show ((j+1:Nat):Int)-1 = j by omega, triple_delta a b c j (by omega)]
    rfl

theorem four_nonneg (a b c r k : Nat) (degree : a+b+c+r = 2*k) :
    0 ≤ delta (extend r (triple a b c)) k := by
  rw [four_centre a b c r k degree]
  by_cases h : k < r
  · rw [triple_negative_index _ _ _ _ (by omega)]; exact Int.le_refl _
  · rw [show (k:Int)-r = ((k-r:Nat):Int) by omega, triple_delta _ _ _ _ (by omega)]
    omega

theorem ends_short (a b c r k : Nat) (degree : a+b+c+r = 2*k) (hs : r ≤ 1) :
    0 ≤ delta (ends r (triple a b c)) k := by
  have h := four_nonneg a b c r k degree
  cases r with
  | zero =>
    simp only [delta, ends, Int.natCast_zero, Int.sub_zero, extend] at *
    omega
  | succ r =>
    have : r = 0 := by omega
    subst r
    simpa [delta, ends, extend] using h

/-- For a negative central difference of M_r C_a C_b C_c, restoring
    u,v,w lengths gives exactly j+1 central copies in the four-chain
    interior product. The endpoint length there is r+u+v+w-2. -/
theorem central_recovery (a b c r k u v w : Nat)
    (degree : a+b+c+r = 2*k)
    (loss : delta (ends r (triple a b c)) k < 0) :
    let j := k+1-r
    2 ≤ r ∧ r ≤ k+1 ∧
    delta (ends r (triple a b c)) k = -1 ∧
    delta (extend (r+u+v+w-2) (triple (a+u) (b+v) (c+w))) ((k+u+v+w-1:Nat):Int) =
      ((j+1:Nat):Int) ∧
    (j = 0 → (a+u)+(b+v)+(c+w) = r+u+v+w-2) := by
  have hr : 2 ≤ r := by
    by_cases h : r ≤ 1
    · have := ends_short a b c r k degree h
      omega
    · omega
  have eq := ends_centre a b c r k degree
  have hk : r ≤ k+1 := by
    by_cases h : r ≤ k+1
    · exact h
    · rw [triple_negative_index a b c _ (by omega),
          triple_negative_index a b c _ (by omega)] at eq
      omega
  let j := k+1-r
  have hj : 2*j ≤ a+b+c := by omega
  rw [show (k:Int)-r+1 = (j:Int) by omega, show (k:Int)-r = (j:Int)-1 by omega,
      previous_delta a b c j hj, triple_delta a b c j hj] at eq
  obtain ⟨hdrop,hgain⟩ := loss_and_recovery a b c j (by omega) u v w
  refine ⟨hr, hk, by omega, ?_, by omega⟩
  rw [four_centre _ _ _ _ _ (by omega),
      show ((k+u+v+w-1:Nat):Int) - ((r+u+v+w-2:Nat):Int) = (j:Int) by omega,
      triple_delta _ _ _ j (by omega), hgain]

#print axioms central_recovery
#print axioms pair_formula
#print axioms triple_delta
#print axioms four_nonneg
end Central
