import PathBudget
namespace Paired.Band.Theta.Many

/-- The last unit path is either absent (no singleton is allowed elsewhere)
or present (every other class is occupied). -/
theorem unit_split (xs : List Nat) (j : Nat) :
    box [1] (fun ys => mark (j+1) (xs++ys)) =
    term noSingle xs (j+1) + term occupied xs j := by
  have a := size_split xs
  have b : support xs≤xs.length := List.length_filter_le _ _
  have e : support (xs++[0])=support xs := by simp [support]
  have g : support (xs++[1])=support xs+1 := by simp [support]
  rw [box,bin_succ]
  simp only [box,bin,Paired.total,show List.range 1=[0] from rfl,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,choose,Nat.one_mul]
  simp only [mark,term,full_support,singles,rk,e,g,List.length_append,List.sum_append,
    List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,List.mem_append,List.mem_cons,
    List.not_mem_nil]
  simp only [Nat.add_zero,Nat.reduceAdd]
  by_cases h : 1 ∈ xs <;> simp [h] <;> (repeat (first | omega | split))

theorem box_add (ns : List Nat) (f g : List Nat → Nat) :
    box ns (fun xs => f xs + g xs) = box ns f + box ns g := by
  induction ns generalizing f g with
  | nil => rfl
  | cons n ns ih =>
    rw [box,box,box,← bin_add]
    apply congrArg (bin n)
    funext x
    exact ih (fun xs => f (x::xs)) (fun xs => g (x::xs))

def rowsOf (ns : List Nat) (f : List Nat → Series) : Series :=
  fun j => box ns (fun xs => f xs j)

theorem move_right (ns : List Nat) (a : Series) (f : List Nat → Series) :
    conv2 a (rowsOf ns f) = rowsOf ns (fun xs => conv2 a (f xs)) := by
  induction ns generalizing f with
  | nil => rfl
  | cons n ns ih =>
    change conv2 a (Paired.collect n (fun x => rowsOf ns (fun xs => f (x::xs)))) = _
    rw [Paired.collect_right]
    simp only [ih]
    rfl

def power (a : Series) : Nat → Series
  | 0 => fun k => if k=0 then 1 else 0
  | n+1 => conv2 a (power a n)

theorem factor (m r : Nat) (p : Nat → Bool) :
    rowsOf (List.replicate r m) (term p) = power (localSeries p m) r := by
  induction r with
  | zero => funext j; change term p [] j = _; cases j <;> simp [power,Paired.term,excess]
  | succ r ih =>
    rw [power,← ih,List.replicate_succ]
    unfold localSeries
    rw [Paired.collect_left]
    simp only [move_right,Paired.join]
    rfl

theorem unit_formula (m r j : Nat) (hm : 0<m) :
    (flats (List.replicate r m ++ [1]) (j+1)).length =
    power (localSeries noSingle m) r (j+1) + power (localSeries occupied m) r j := by
  rw [graphic_box,split_box,← factor,← factor]
  · simp only [unit_split,box_add]; rfl
  · intro x h; simp at h; omega

#print axioms unit_formula
end Paired.Band.Theta.Many
