import RatioOrder
namespace Paired.Band.Theta.Many

theorem pascal_row (n d i : Nat) :
    row (choose (n+1)) d i = row (choose n) d i + row (choose n) (d+1) i := by
  unfold row
  split
  next h =>
    by_cases e : i=d
    · subst i; simp [choose]
    rw [if_pos (by omega),show i-d=i-(d+1)+1 by omega,choose,Nat.add_comm]
  next => simp [show ¬d+1≤i by omega]

theorem tp_bin (n : Nat) : TP (choose n) := by
  induction n with
  | zero =>
    intro d e l i j h
    by_cases z : d=j
    · have : i=d ∧ e=d ∨ i<e := by omega
      rcases this with ⟨rfl,rfl⟩|t
      · exact Nat.le_of_eq (Nat.mul_comm _ _)
      · simp [row,show ¬e≤i by omega]
    by_cases t : d≤j
    · simp [row,t,choose_zero 0 (j-d) (by omega)]
    simp [row,t]
  | succ n ih =>
    intro d e l i j h
    by_cases z : d=e
    · subst e; exact Nat.le_of_eq (Nat.mul_comm _ _)
    have a := ih d e l i j h
    have b := ih d (e+1) (by omega) i j h
    have c := ih (d+1) e (by omega) i j h
    have u := ih (d+1) (e+1) (by omega) i j h
    simp only [pascal_row,Nat.add_mul,Nat.mul_add]
    omega

theorem tp_occupied (n : Nat) : TP (localSeries occupied n) := by
  intro d e de i j ij
  by_cases z : e≤i
  · have a := tp_bin n d e de (i+1) (j+1) (by omega)
    simp only [row,if_pos (show d≤i by omega),if_pos (show d≤j by omega),
      if_pos (show e≤j by omega),if_pos z,positive_factor]
    simpa only [row,if_pos (show d≤i+1 by omega),if_pos (show e≤i+1 by omega),
      if_pos (show d≤j+1 by omega),if_pos (show e≤j+1 by omega),
      Nat.succ_sub (show d≤i by omega),Nat.succ_sub (show d≤j by omega),
      Nat.succ_sub z,Nat.succ_sub (show e≤j by omega)] using a
  simp [row,z]

theorem local_eq (n i : Nat) (h : 0<i) :
    localSeries noSingle n i=localSeries occupied n i := by
  rw [free_factor,thick_factor,positive_factor,if_neg (by omega),if_pos (by omega)]

theorem local_le (n i : Nat) (p : 0<n) :
    localSeries noSingle n i≤localSeries occupied n i := by
  cases i with
  | zero => simpa [free_factor,positive_factor,choose_one_eq] using (show 1≤n by omega)
  | succ i => rw [local_eq _ _ (by omega)]; exact Nat.le_refl _

theorem tp_free (n : Nat) (p : 0<n) : TP (localSeries noSingle n) := by
  intro d e de i j ij
  by_cases z : e≤i
  · by_cases u : d=e
    · subst e; exact Nat.le_of_eq (Nat.mul_comm _ _)
    by_cases v : i=j
    · subst j; exact Nat.le_refl _
    have a := tp_occupied n d e de i j ij
    simp only [row,if_pos (show d≤i by omega),if_pos (show d≤j by omega),
      if_pos (show e≤j by omega),if_pos z] at a ⊢
    rw [local_eq n (i-d) (by omega),local_eq n (j-e) (by omega)]
    exact Nat.le_trans (Nat.mul_le_mul (local_le _ _ p) (local_le _ _ p)) a
  simp [row,z]

theorem lr_local (n : Nat) (p : 0<n) :
    LR (localSeries occupied n) (localSeries noSingle n) := by
  intro i j ij
  by_cases e : i=j
  · subst j; exact Nat.le_refl _
  rw [local_eq n j (by omega),Nat.mul_comm (localSeries occupied n i)]
  exact Nat.mul_le_mul_left _ (local_le _ _ p)

theorem conv_le {a b f g : Series} (h : ∀ i, a i≤b i) (t : ∀ i, f i≤g i) (k : Nat) :
    conv2 a f k ≤ conv2 b g k := by
  rw [← dot_eq _ _ k (k+1) (by omega),← dot_eq b g k (k+1) (by omega)]
  apply sums_le
  intro i
  apply Nat.mul_le_mul (h i)
  unfold row
  split
  · apply t
  · exact Nat.le_refl _

theorem paired_conv {a b f g : Series} (af : TP a) (gg : TP g)
    (ab : LR a b) (fg : LR f g) (le : ∀ i, b i≤a i) :
    LR (conv2 a f) (conv2 b g) := by
  have l := lr_conv fg af
  rw [sym_conv f a,sym_conv g a] at l
  have r := lr_conv ab gg
  intro i j ij
  by_cases z : conv2 b g i=0
  · simp [z]
  have u := conv_le (f:=g) (g:=g) le (fun _ => Nat.le_refl _) i
  apply Nat.le_of_mul_le_mul_left _ (show 0<conv2 a g i by omega)
  have a₁ := Nat.mul_le_mul_right (conv2 b g i) (l i j ij)
  have a₂ := Nat.mul_le_mul_left (conv2 a f i) (r i j ij)
  simp only [Nat.mul_assoc,Nat.mul_left_comm] at a₁ a₂ ⊢
  omega

def layer (ns : List Nat) (p : Nat → Bool) := rowsOf ns (term p)
abbrev Arow (ns : List Nat) := layer ns occupied
abbrev Prow (ns : List Nat) := layer ns noSingle

theorem layer_step (n : Nat) (ns : List Nat) (p : Nat → Bool) :
    layer (n::ns) p=conv2 (localSeries p n) (layer ns p) := by
  unfold layer localSeries
  rw [Paired.collect_left]
  simp only [move_right,Paired.join]
  rfl

theorem empty_layer (p : Nat → Bool) : layer [] p=choose 0 := by
  funext k
  cases k <;> simp [layer,rowsOf,box,term,excess,choose]

theorem products (ns : List Nat) (pos : ∀ n ∈ ns, 0<n) :
    TP (Arow ns) ∧ TP (Prow ns) ∧ LR (Arow ns) (Prow ns) ∧ ∀ i, Prow ns i≤Arow ns i := by
  induction ns with
  | nil =>
    unfold Arow Prow
    rw [empty_layer,empty_layer]
    exact ⟨tp_bin 0,tp_bin 0,fun _ _ _ => Nat.le_of_eq (Nat.mul_comm _ _),fun _ => Nat.le_refl _⟩
  | cons n ns ih =>
    rw [List.forall_mem_cons] at pos
    obtain ⟨a,b,c,d⟩ := ih pos.2
    unfold Arow Prow
    rw [layer_step,layer_step]
    exact ⟨tp_conv (tp_occupied n) a,tp_conv (tp_free n pos.1) b,
      paired_conv (tp_occupied n) b (lr_local n pos.1) c (fun i => local_le n i pos.1),
      conv_le (fun i => local_le n i pos.1) d⟩

#print axioms products
end Paired.Band.Theta.Many
