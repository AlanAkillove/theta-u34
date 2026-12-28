import BoundaryGoal
namespace Paired.Band

def coord (r : Profile) (i : Nat) : Nat :=
  match i with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | _ => r.2.2.2

def touching (s r : Profile) (i : Nat) := coord s i = coord r i

def twoFaces (s r : Profile) := ∃ i ∈ axes, ∃ j ∈ axes, i ≠ j ∧ touching s r i ∧ touching s r j

theorem triple_all (q : Load) (v : valid q) (m : multiplicity q = 3) :
    ∀ i ∈ axes, (absentX q i || absentY q i) = true := by
  let f := fun i => absentX q i || absentY q i
  let is := axes.filter f
  have h := disjoint_count q v is (fun _ e => (List.mem_filter.mp e).1)
  have ex : is.filter (absentX q) = axes.filter (absentX q) := by
    unfold is
    rw [List.filter_filter]
    congr 1
    funext i
    simp [f]; grind
  have ey : is.filter (absentY q) = axes.filter (absentY q) := by
    unfold is
    rw [List.filter_filter]
    congr 1
    funext i
    simp [f]; grind
  rw [ex,ey] at h
  have le : is.length ≤ 4 := List.length_filter_le _ _
  suffices is.length = 4 from List.length_filter_eq_length_iff.mp this
  unfold multiplicity at m
  generalize (List.filter (absentX q) axes).length = a at *
  generalize (List.filter (absentY q) axes).length = b at *
  by_cases ha : a ≤ 1
  · have := Nat.mul_le_mul_right b ha
    have : a ≠ 0 := by intro e; simp [e] at m
    omega
  by_cases hb : b ≤ 1
  · have := Nat.mul_le_mul_left a hb
    have : b ≠ 0 := by intro e; simp [e] at m
    omega
  omega

theorem outside_pair (i j : Nat) : ∃ l ∈ axes, ∃ n ∈ axes, l ≠ n ∧ l ≠ i ∧ l ≠ j ∧ n ≠ i ∧ n ≠ j := by
  let rs := (axes.erase i).erase j
  have cut (xs : List Nat) (x : Nat) : xs.length ≤ (xs.erase x).length + 1 := by
    rw [List.length_erase]
    split <;> omega
  have a : 4 ≤ (axes.erase i).length + 1 := cut axes i
  have b : (axes.erase i).length ≤ rs.length + 1 := cut (axes.erase i) j
  have nd : rs.Nodup := (List.nodup_range.erase i).erase j
  have sub (x : Nat) (hx : x ∈ rs) : x ∈ axes ∧ x ≠ i ∧ x ≠ j := by
    have u := (List.Nodup.mem_erase_iff (List.nodup_range.erase i)).mp hx
    have w := (List.Nodup.mem_erase_iff List.nodup_range).mp u.2
    exact ⟨w.2,w.1,u.1⟩
  have len : 2 ≤ rs.length := by omega
  generalize rs = xs at sub nd len
  match xs with
  | [] | [_] => simp at len
  | l::n::xs =>
    have hl := sub l (by simp)
    have hn := sub n (by simp)
    exact ⟨l,hl.1,n,hn.1,by simp at nd; exact nd.1.1,hl.2.1,hl.2.2,hn.2.1,hn.2.2⟩


theorem necessary (s r : Profile) (i j : Nat) (hi : i ∈ axes) (hj : j ∈ axes)
    (f : Bool) (q : Load) (v : valid q)
    (face : ∀ n ∈ axes, (absentX q n || absentY q n) = true →
      (if f then n==i || n==j else !(n==i || n==j)) = false → touching s r n)
    (nz : (dual i j f).pay q ≠ 0) : twoFaces s r := by
  simp only [dual,Bool.and_eq_true] at nz
  split at nz
  next h =>
    obtain ⟨x,y⟩ := h
    cases f with
    | false =>
      have ne : i ≠ j := by
        intro eq
        subst j
        have a := v i hi
        simp only [absentX,absentY,covered,beq_iff_eq] at x y a
        omega
      exact ⟨i,hi,j,hj,ne,face i hi (by simp [x]) (by simp),face j hj (by simp [y]) (by simp)⟩
    | true =>
      have m : multiplicity q = 3 := by
        by_cases e : multiplicity q = 3
        · exact e
        · simp [fee,e] at nz
      obtain ⟨a,ha,b,hb,ne,ai,aj,bi,bj⟩ := outside_pair i j
      have all := triple_all q v m
      exact ⟨a,ha,b,hb,ne,face a ha (all _ ha) (by simp [ai,aj]),
        face b hb (all _ hb) (by simp [bi,bj])⟩
  next => contradiction

theorem force_low (p : Packet) (n : Nat) (q : Key) (b : Bool)
    (mem : p ∈ packets n) (ok : allowed p b q) (miss : q.1=0 ∨ q.2=0)
    (low : b=false) : n=degree p := by
  apply Classical.byContradiction
  intro ne
  have := ok.2 (pure_of_ne mem ne) low
  omega

theorem thin_term (a b c d k i j : Nat) (hi : i ∈ axes) (hj : j ∈ axes)
    (f : Bool) (p : Cells) (mem : p ∈ grid a b c d) (thin : ¬twoFaces (a,b,c,d) (address p)) :
    cell (dual i j f).mask (charge .boundary k (dual i j f)) p = 0 := by
  simp only [grid,List.mem_flatMap,List.mem_map] at mem
  obtain ⟨A,hA,B,hB,C,hC,D,hD,rfl⟩ := mem
  apply read_zero
  intro u hu
  apply read_zero
  intro v hv
  apply read_zero
  intro w hw
  apply read_zero
  intro z hz
  suffices eq : (dual i j f).pay (u,v,w,z) = 0 by simp [charge,eq]
  apply Classical.byContradiction
  intro nz
  apply thin
  refine necessary _ _ _ _ hi hj f _ (valid_make u v w z hu.1 hv.1 hw.1 hz.1) ?_ nz
  intro n hn miss low
  have : n < 4 := List.mem_range.mp hn
  simp only [absentX,absentY,Bool.or_eq_true,beq_iff_eq] at miss
  match n with
  | 0 => exact force_low _ _ _ _ hA hu miss low
  | 1 => exact force_low _ _ _ _ hB hv miss low
  | 2 => exact force_low _ _ _ _ hC hw miss low
  | 3 => exact force_low _ _ _ _ hD hz miss low
  | _+4 => omega

theorem thin_row (a b c d k : Nat) (r : Profile) (thin : ¬ twoFaces (a,b,c,d) r) :
    (row (grid a b c d) k r).boundary = 0 := by
  apply map_vanish
  intro p hp
  obtain ⟨mem,eq⟩ := List.mem_filter.mp hp
  rw [beq_iff_eq] at eq
  subst r
  simp only [assigned,tickets,sum_flat]
  apply map_vanish
  intro i hi
  apply map_vanish
  intro j hj
  simp [thin_term a b c d k i j hi hj false p mem thin,
    thin_term a b c d k i j hi hj true p mem thin]

theorem gap_of_pairs (a b c d k : Nat) (hk : k+1 ≠ 2)
    (h : ∀ i j l n, i+2 ≤ a → j+2 ≤ b → l+2 ≤ c → n+2 ≤ d →
      active i j l n k →
      ∀ r ∈ addresses (grid i j l n), twoFaces (i,j,l,n) r →
        pairBudget (grid i j l n) k r) :
    inequality a b c d k := by
  apply off_two_of_boundary _ _ _ _ _ hk
  intro i j l n hi hj hl hn act r hr _
  by_cases pair : twoFaces (i,j,l,n) r
  · exact h i j l n hi hj hl hn act r hr pair
  · have zero := thin_row i j l n k r pair
    have pos := row_pos (grid i j l n) k r
    exact ⟨fun _ => by rw [zero]; omega,fun _ => by rw [zero]; omega⟩

#print axioms thin_row
#print axioms gap_of_pairs

end Paired.Band
