import SupportSplit
namespace Paired

def convSum (a b : Series) (k : Nat) : Nat → Nat
  | 0 => a 0 * b k
  | d+1 => convSum a b k d + a (d+1) * b (k - (d+1))

def conv2 (a b : Series) (k : Nat) := convSum a b k k

def conv4 (a b c d : Series) := conv2 (conv2 a b) (conv2 c d)

/-- Only one split of the total degree can contribute for fixed occupancies. -/
theorem one_split (p : Nat → Bool) (xs : List Nat) (b : Series) (k d : Nat) :
    convSum (term p xs) b k d =
      if xs.all p ∧ excess xs ≤ d then b (k - excess xs) else 0 := by
  induction d with
  | zero =>
    by_cases h : excess xs = 0
    · simp [convSum, term, h]; split <;> simp
    · simp [convSum, term, h]
  | succ d ih =>
    rw [convSum, ih]
    by_cases h : excess xs = d+1
    · simp [term, h, Nat.not_succ_le_self]; split <;> simp
    · have he : excess xs ≤ d+1 ↔ excess xs ≤ d := by omega
      simp [term, h, he]

theorem join (p : Nat → Bool) (xs ys : List Nat) :
    conv2 (term p xs) (term p ys) = term p (xs ++ ys) := by
  funext k
  rw [conv2, one_split]
  have e : excess (xs ++ ys) = excess xs + excess ys := by simp [excess]
  unfold term
  rw [e, List.all_append]
  by_cases h : excess xs ≤ k
  · have he : excess ys = k - excess xs ↔ excess xs + excess ys = k := by omega
    cases xs.all p <;> simp [h, he]
  · have he : excess xs + excess ys ≠ k := by omega
    simp [h, he]

def collect (n : Nat) (f : Nat → Series) : Series := fun k => bin n fun x => f x k

theorem collect_left (n : Nat) (a : Nat → Series) (b : Series) :
    conv2 (collect n a) b = collect n (fun x => conv2 (a x) b) := by
  funext k
  suffices ∀ d, convSum (collect n a) b k d = bin n (fun x => convSum (a x) b k d) from this k
  intro d
  induction d with
  | zero => simp only [convSum, collect, bin_mul]
  | succ d ih => simp only [convSum, ih, collect, bin_add, bin_mul]

theorem collect_right (n : Nat) (a : Series) (b : Nat → Series) :
    conv2 a (collect n b) = collect n (fun x => conv2 a (b x)) := by
  have scale (c : Nat) (f : Nat → Nat) : bin n (fun x => c * f x) = c * bin n f := by
    simp only [Nat.mul_comm c, bin_mul]
  funext k
  suffices ∀ d, convSum a (collect n b) k d = bin n (fun x => convSum a (b x) k d) from this k
  intro d
  induction d with
  | zero => simp only [convSum, collect, scale]
  | succ d ih => simp only [convSum, ih, collect, bin_add, scale]

def localSeries (p : Nat → Bool) (n : Nat) := collect n fun x => term p [x]
def product4 (p : Nat → Bool) (a b c d : Nat) :=
  conv4 (localSeries p a) (localSeries p b) (localSeries p c) (localSeries p d)

theorem product_count (p : Nat → Bool) (a b c d k : Nat) :
    product4 p a b c d k =
      bin a fun u => bin b fun v => bin c fun w => bin d fun z => term p [u,v,w,z] k := by
  have two (m n : Nat) : conv2 (localSeries p m) (localSeries p n) =
      collect m (fun u => collect n (fun v => term p [u,v])) := by
    unfold localSeries
    rw [collect_left]
    simp only [collect_right, join]
    rfl
  rw [product4, conv4, two, two]
  simp only [collect_left]
  simp only [collect_right, join]
  rfl

#print axioms join
#print axioms product_count
end Paired
