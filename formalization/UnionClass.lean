import BlockSum
namespace Paired

def bin (n : Nat) (f : Nat → Nat) := total (List.range (n+1)) fun k => choose n k * f k

theorem choose_zero (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega)]

theorem bin_add (n : Nat) (f g : Nat → Nat) :
    bin n (fun k => f k + g k) = bin n f + bin n g := by
  simp only [bin, Nat.mul_add, total_add]

theorem bin_succ (n : Nat) (f : Nat → Nat) :
    bin (n+1) f = bin n f + bin n (fun k => f (k+1)) := by
  have tail : f 0 + total (List.range (n+1)) (fun k => choose n (k+1) * f (k+1)) =
      bin n f := by
    have drop : total (List.range (n+1)) (fun k => choose n (k+1) * f (k+1)) =
        total (List.range n) (fun k => choose n (k+1) * f (k+1)) := by
      rw [List.range_succ]
      simp [total, choose_zero n (n+1) (by omega)]
    rw [drop, bin, List.range_succ_eq_map]
    simp [total, Function.comp_def, choose]
  unfold bin at *
  rw [List.range_succ_eq_map (n := n+1)]
  have shift : ∀ g : Nat → Nat, total (0 :: (List.range (n+1)).map Nat.succ) g =
      g 0 + total (List.range (n+1)) (fun k => g (k+1)) := by
    intro g; simp [total, Function.comp_def]
  rw [shift]
  simp only [choose, Nat.one_mul, Nat.add_mul, total_add]
  omega

def bothSum (n : Nat) (f : Key → Nat) := bin n fun x => bin n fun y => f (x,y)
def grouped (n : Nat) (f : Key → Nat) := bin n fun t => labelled t f

def leftF (f : Key → Nat) (p : Key) := f (p.1+1,p.2)
def rightF (f : Key → Nat) (p : Key) := f (p.1,p.2+1)
def bothF (f : Key → Nat) (p : Key) := f (p.1+1,p.2+1)

theorem labelled_succ (t : Nat) (f : Key → Nat) :
    labelled (t+1) f = labelled t (leftF f) + (labelled t (rightF f) + labelled t (bothF f)) := by
  simp [labelled, total, words, List.sum_append, Function.comp_def, label, nx, ny,
    leftF, rightF, bothF]

theorem union_class (n : Nat) (f : Key → Nat) : bothSum n f = grouped n f := by
  induction n generalizing f with
  | zero => simp [bothSum, grouped, bin, labelled, total, words, label, nx, ny, choose]
  | succ n ih =>
    have h : bothSum (n+1) f = bothSum n f + bothSum n (rightF f) +
        (bothSum n (leftF f) + bothSum n (bothF f)) := by
      simp only [bothSum, bin_succ, bin_add, leftF, rightF, bothF]
    rw [h, ih, ih, ih, ih]
    simp only [grouped, bin_succ, labelled_succ, bin_add]
    omega

#print axioms union_class
end Paired
