import DirectPowers
namespace Paired.Band.Theta.Many

/-- Likelihood-ratio order, written without quotients. -/
def LR (a b : Series) := ∀ i j, i≤j → a j*b i≤a i*b j
def row (a : Series) (d i : Nat) := if d≤i then a (i-d) else 0
def TP (a : Series) := ∀ d e, d≤e → LR (row a d) (row a e)

def accum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => accum f n + f n

theorem cross_minor (a b c d u v x y : Nat) (h : b*c≤a*d) (g : v*x≤u*y) :
    a*v*(d*x)+b*y*(c*u) ≤ a*u*(d*y)+b*x*(c*v) := by
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le g
  have t : (a*d)*(v*x)+(b*c)*(u*y)≤(a*d)*(u*y)+(b*c)*(v*x) := by
    rw [hp,hq]
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using t

theorem sums_minor (a b c d : Series) (n : Nat)
    (h : ∀ i j, i≤j → a i*b j+a j*b i≤c i*d j+c j*d i)
    (diag : ∀ i, a i*b i=c i*d i) :
    accum a n*accum b n ≤ accum c n*accum d n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    have aux : ∀ k, k≤n → accum a k*b n+a n*accum b k ≤ accum c k*d n+c n*accum d k := by
      intro k
      induction k with
      | zero => simp [accum]
      | succ k step =>
        intro hk
        have := h k n (by omega)
        have := step (by omega)
        simp only [accum,Nat.add_mul,Nat.mul_add]
        omega
    have := aux n (by omega)
    simp only [accum,Nat.add_mul,Nat.mul_add,diag]
    omega

theorem sums_le (a b : Series) (n : Nat) (h : ∀ i, a i≤b i) :
    accum a n≤accum b n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (h n)

theorem dot_eq (a b : Series) (k n : Nat) (hn : k<n) :
    accum (fun i => a i*row b i k) n = conv2 a b k := by
  have part (d : Nat) (hd : d≤k) :
      accum (fun i => a i*row b i k) (d+1) = convSum a b k d := by
    induction d with
    | zero => simp [accum,row,convSum]
    | succ d ih => rw [accum,ih (by omega),convSum,row,if_pos hd]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=k
    · subst n; exact part k (by omega)
    rw [accum,ih (by omega),row,if_neg (by omega)]
    simp

theorem lr_conv {a b f : Series} (h : LR a b) (g : TP f) :
    LR (conv2 a f) (conv2 b f) := by
  intro i j ij
  generalize hn : j+1=n
  rw [← dot_eq a f j n (by omega),← dot_eq b f i n (by omega),
      ← dot_eq a f i n (by omega),← dot_eq b f j n (by omega)]
  apply sums_minor
  · intro l r e
    exact cross_minor _ _ _ _ _ _ _ _ (h l r e) (g l r e i j ij)
  · intro l; simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem head_accum (f : Series) (n : Nat) :
    accum f (n+1)=f 0+accum (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,Nat.add_assoc]; rfl

theorem row_conv (a b : Series) (d : Nat) :
    row (conv2 a b) d = conv2 (row a d) b := by
  funext k
  induction d generalizing k with
  | zero => simp [show row a 0=a by funext i; simp [row],row]
  | succ d ih =>
    cases k with
    | zero => simp [row,conv2,convSum]
    | succ k =>
      rw [← dot_eq _ b (k+1) (k+2) (by omega),head_accum,
        show row (conv2 a b) (d+1) (k+1)=row (conv2 a b) d k by simp [row],
        ih,← dot_eq _ b k (k+1) (by omega)]
      simp [row]

theorem tp_conv {a b : Series} (h : TP a) (g : TP b) : TP (conv2 a b) := by
  intro d e le
  rw [row_conv,row_conv]
  exact lr_conv (h d e le) g

theorem flip_accum (f : Series) (k : Nat) :
    accum f (k+1)=accum (fun i => f (k-i)) (k+1) := by
  induction k generalizing f with
  | zero => simp [accum]
  | succ k ih =>
    rw [accum,ih f,head_accum (fun i => f (k+1-i))]
    simp [Nat.add_comm]

theorem sym_conv (a b : Series) : conv2 a b=conv2 b a := by
  funext k
  rw [← dot_eq _ _ k (k+1) (by omega),← dot_eq b a k (k+1) (by omega),flip_accum]
  suffices ∀ n, n≤k+1 → accum (fun i => a (k-i)*row b (k-i) k) n =
      accum (fun i => b i*row a i k) n from this _ (by omega)
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    rw [accum,accum,ih (by omega)]
    simp [row,show n≤k by omega,show k-(k-n)=n by omega,Nat.mul_comm]

#print axioms tp_conv
end Paired.Band.Theta.Many
