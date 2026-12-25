import UnionPairs

namespace Paired
inductive Part where
  | left | right | both
  deriving DecidableEq, Repr
open Part

abbrev Covered := {p : Bool × Bool // p.1 || p.2}

def encode : Part → Covered
  | left => ⟨(true,false),rfl⟩
  | right => ⟨(false,true),rfl⟩
  | both => ⟨(true,true),rfl⟩

def decode (p : Covered) : Part :=
  if p.val.1 then (if p.val.2 then both else left) else right

theorem decode_encode (w : List Part) : (w.map encode).map decode = w := by
  have h : decode ∘ encode = id := by funext p; cases p <;> rfl
  simp [h]

theorem encode_decode (w : List Covered) : (w.map decode).map encode = w := by
  have h : encode ∘ decode = id := by
    funext ⟨⟨x,y⟩,h⟩
    cases x <;> cases y <;> first | rfl | contradiction
  simp [h]

def words : Nat → List (List Part)
  | 0 => [[]]
  | n+1 => (words n).map (left :: ·) ++
            ((words n).map (right :: ·) ++ (words n).map (both :: ·))

theorem mem_words (w : List Part) (n : Nat) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons p w => cases p <;> simp [words, ih]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.nodup_append]
    simp [List.Nodup, List.pairwise_map] at *
    refine ⟨ih, ?_⟩
    intro a _ b hb
    rcases hb with ⟨w, _, rfl⟩ | ⟨w, _, rfl⟩ <;> simp

def nx : List Part → Nat
  | [] => 0
  | right :: w => nx w
  | _ :: w => nx w + 1

def ns : List Part → Nat
  | [] => 0
  | both :: w => ns w + 1
  | _ :: w => ns w

def ny : List Part → Nat
  | [] => 0
  | left :: w => ny w
  | _ :: w => ny w + 1

theorem sizes (w : List Part) :
    ns w ≤ nx w ∧ nx w ≤ w.length ∧ ny w = w.length - nx w + ns w := by
  induction w with
  | nil => simp [nx, ns, ny]
  | cons p w ih => cases p <;> simp [nx, ns, ny] <;> omega

def matchesRow (a s : Nat) (w : List Part) : Bool :=
  nx w == a && ns w == s

theorem multiplicity (t a s : Nat) :
    (words t).countP (matchesRow a s) = choose t a * choose a s := by
  induction t generalizing a s with
  | zero => cases a <;> cases s <;> simp [words, matchesRow, nx, ns, choose]
  | succ t ih =>
    unfold matchesRow at *
    cases a <;> cases s <;>
      simp [words, List.countP_map, Function.comp_def, nx, ns, ih, choose,
        Nat.add_mul, Nat.mul_add] <;> omega

/-- Every row used by the coefficient evaluator has the labelled multiplicity
    of its two set sizes, including when the union is empty. -/
theorem row_exact (t : Nat) (r : Row) (hr : r ∈ rows t) :
    (words t).countP (fun w => nx w == r.x && ny w == r.y) = r.weight := by
  simp only [rows, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨a, ha, s, hs, rfl⟩ := hr
  change (words t).countP (fun w => nx w == a && ny w == t-a+s) =
    choose t a * choose a s
  rw [← multiplicity]
  apply List.countP_congr
  intro w hw
  have hw' := (mem_words w t).mp hw
  have hy := sizes w
  by_cases hx : nx w = a
  · have eq : ny w = t-a+s ↔ ns w = s := by omega
    simp [matchesRow, hx, eq]
  · simp [matchesRow, hx]

theorem row_complete (t : Nat) (w : List Part) (hw : w.length = t) :
    ∃ r ∈ rows t, r.x = nx w ∧ r.y = ny w := by
  obtain ⟨h1, h2, h3⟩ := sizes w
  refine ⟨⟨nx w, t-nx w+ns w, choose t (nx w) * choose (nx w) (ns w)⟩,
    ?_, rfl, by simp [← hw, h3]⟩
  simp only [rows, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨nx w, by omega, ns w, by omega, rfl⟩

theorem encoded_sizes (w : List Part) :
    (w.map encode).countP (fun p => p.val.1) = nx w ∧
    (w.map encode).countP (fun p => p.val.2) = ny w ∧
    (w.map encode).countP (fun p => p.val.1 && p.val.2) = ns w := by
  induction w with
  | nil => simp [nx, ny, ns]
  | cons p w ih =>
    cases p <;> simp [encode, nx, ny, ns, ih.1, ih.2.1, ih.2.2]

theorem row_keys_unique (t : Nat) :
    ((rows t).map (fun r => (r.x, r.y))).Nodup := by
  rw [List.Nodup, List.pairwise_map, rows, List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    apply List.pairwise_lt_range.imp
    intro i j h
    simp
    omega
  · apply List.pairwise_lt_range.imp
    intro a b hab x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    simp [Nat.ne_of_lt hab]

#print axioms encoded_sizes
#print axioms row_keys_unique
#print axioms decode_encode
#print axioms encode_decode
#print axioms words_nodup
#print axioms multiplicity
#print axioms row_exact
#print axioms row_complete
end Paired
