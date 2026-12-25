import Donor
namespace Paired.Band

theorem mixed_expansion (a b c d : Packet) (k : Nat) :
    assigned .mixed k (a,b,c,d) =
      12 * lossAt 0 1 2 3 k a b c d +
      12 * lossAt 1 0 2 3 k b a c d +
      12 * lossAt 2 0 1 3 k c a b d +
      12 * lossAt 3 0 1 2 k d a b c := by
  rw [assigned,tickets,show axes=[0,1,2,3] by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,single_cell,
    point_form _ 0 (by decide),point_form _ 1 (by decide),point_form _ 2 (by decide),
    point_form _ 3 (by decide)]
  rw [pull a b 1 0,pull b c 2 1,pull a c 2 0,
      pull c d 3 2,pull b d 3 1,pull a d 3 0]
  simp only [lossAt,Int.add_assoc]

theorem endpoint (I W : Int) (S : Nat) (p : Packet) (M : Int)
    (h : Controls I W S p M) :
    0 ≤ M ∨ (W ≤ I ∧ W+2*M ≥ 0 ∧
      (¬ stopped p → 0 < p.width ∧ 0 ≤ W+3*M ∧ (I < 2*W → 2*p.width=S))) := by
  by_cases neg : M < 0
  · obtain ⟨hp,w,c,e⟩ := h neg
    have ex : ∃ n, p = .low n := by cases p <;> simp_all [pure]
    obtain ⟨n,rfl⟩ := ex
    change 0 ≤ W+((n:Int)+2)*M at c
    have x := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n)
      (show M ≤ 0 by omega)
    rw [Int.add_mul] at c
    refine Or.inr ⟨w,by omega,fun ok => ?_⟩
    have pos : 0 < n := by cases n <;> simp_all [stopped]
    have y := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:Int)-1 by omega)
      (show M ≤ 0 by omega)
    rw [Int.sub_mul,Int.one_mul] at y
    exact ⟨pos,by omega,e⟩
  exact Or.inl (by omega)

/-- If the restored mass is less than two copies, every negative
endpoint occupies half the total width. At most two can fit. -/
theorem regular (I W A B C D : Int) (a b c d : Nat) (pos : 0 ≤ I)
    (ha : A ≥ 0 ∨ (W ≤ I ∧ 0<a ∧ 0 ≤ W+3*A ∧ (I<2*W → 2*a=a+b+c+d)))
    (hb : B ≥ 0 ∨ (W ≤ I ∧ 0<b ∧ 0 ≤ W+3*B ∧ (I<2*W → 2*b=a+b+c+d)))
    (hc : C ≥ 0 ∨ (W ≤ I ∧ 0<c ∧ 0 ≤ W+3*C ∧ (I<2*W → 2*c=a+b+c+d)))
    (hd : D ≥ 0 ∨ (W ≤ I ∧ 0<d ∧ 0 ≤ W+3*D ∧ (I<2*W → 2*d=a+b+c+d))) :
    0 ≤ 2*I + 3*(A+B+C+D) := by
  by_cases two : 2*W ≤ I
  · omega
  · omega

theorem aligned (a b c d : Packet) (k : Nat) :
    let I := income a b c d k
    let W := weight4 a b c d
    let S := width4 a b c d
    Controls I W S a (lossAt 0 1 2 3 k a b c d) ∧
    Controls I W S b (lossAt 1 0 2 3 k b a c d) ∧
    Controls I W S c (lossAt 2 0 1 3 k c a b d) ∧
    Controls I W S d (lossAt 3 0 1 2 k d a b c) := by
  have h₁ := control 1 0 2 3 k b a c d (by decide) (by decide) (by decide)
  have h₂ := control 2 0 1 3 k c a b d (by decide) (by decide) (by decide)
  have h₃ := control 3 0 1 2 k d a b c (by decide) (by decide) (by decide)
  refine ⟨control _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide),?_,?_,?_⟩
  · unfold income at h₁
    rw [consume_comm b a] at h₁
    simpa only [weight4,bulk,width4,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,
      Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,income] using h₁
  · unfold income at h₂
    rw [consume_comm c a,consume_comm c b] at h₂
    simpa only [weight4,bulk,width4,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,
      Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,income] using h₂
  · unfold income at h₃
    rw [consume_comm d a,consume_comm d b,consume_comm d c] at h₃
    simpa only [weight4,bulk,width4,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,
      Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,income] using h₃

def ordinary (r : Profile) : Prop := 0<r.1 ∧ 0<r.2.1 ∧ 0<r.2.2.1 ∧ 0<r.2.2.2

theorem stop_iff (p : Packet) : ¬stopped p ↔ 0 < degree p := by
  match p with
  | .low 0 | .low (_+1) | .high _ | .inner _ => simp [degree,stopped] <;> omega


theorem normal_cost {I W M : Int} {S : Nat} {p : Packet}
    (h : Controls I W S p M) (ok : ¬ stopped p) :
    M ≥ 0 ∨ (W ≤ I ∧ 0<p.width ∧ 0 ≤ W+3*M ∧ (I<2*W → 2*p.width=S)) := by
  rcases endpoint _ _ _ _ _ h with e|⟨w,_,q⟩
  · exact Or.inl e
  · exact Or.inr ⟨w,q ok⟩

theorem exceptional_cost {I W M : Int} {S : Nat} {p : Packet} (pos : 0 ≤ I)
    (h : Controls I W S p M) : 0 ≤ I+2*M := by
  rcases endpoint _ _ _ _ _ h with e|⟨w,l,_⟩ <;> omega

theorem mixed_cell (p : Cells) (k : Nat) :
    let I := assigned .inside k p
    let M := assigned .mixed k p
    (ordinary (address p) → 0 ≤ 2*I + 3*M) ∧
    (¬ordinary (address p) → 0 ≤ I + 2*M) := by
  rcases p with ⟨a,b,c,d⟩
  have pos : 0 ≤ income a b c d k :=
    consume_good _ _ (consume_good _ _ (consume_good _ _ (consume_good _ _ (test_good k)))) 0 1
  have inc : assigned .inside k (a,b,c,d) = 12 * income a b c d k := inside_cell _ _
  obtain ⟨ha,hb,hc,hd⟩ := aligned a b c d k
  simp only [inc,mixed_expansion,ordinary,address,← stop_iff]
  constructor
  · rintro ⟨u,v,w,z⟩
    have e := regular _ _ _ _ _ _ a.width b.width c.width d.width pos
      (normal_cost ha u) (normal_cost hb v) (normal_cost hc w) (normal_cost hd z)
    omega
  · intro nh
    have limA := exceptional_cost pos ha
    have limB := exceptional_cost pos hb
    have limC := exceptional_cost pos hc
    have limD := exceptional_cost pos hd
    have zA := stopped_zero 0 1 2 3 k a b c d (by decide) (by decide) (by decide)
    have zB := stopped_zero 1 0 2 3 k b a c d (by decide) (by decide) (by decide)
    have zC := stopped_zero 2 0 1 3 k c a b d (by decide) (by decide) (by decide)
    have zD := stopped_zero 3 0 1 2 k d a b c (by decide) (by decide) (by decide)
    by_cases u : stopped a
    · rw [zB (.inl u),zC (.inl u),zD (.inl u)]
      omega
    by_cases v : stopped b
    · rw [zA (.inl v),zC (.inr (.inl v)),zD (.inr (.inl v))]
      omega
    by_cases w : stopped c
    · rw [zA (.inr (.inl w)),zB (.inr (.inl w)),zD (.inr (.inr w))]
      omega
    have z : stopped d := by grind
    rw [zA (.inr (.inr z)),zB (.inr (.inr z)),zC (.inr (.inr z))]
    omega

theorem mixed_row (xs : List Cells) (k : Nat) (r : Profile) :
    let l := row xs k r
    (ordinary r → 0 ≤ 2*l.inside + 3*l.mixed) ∧
    (¬ordinary r → 0 ≤ l.inside + 2*l.mixed) := by
  simp only [row,subtotal]
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.filter_cons]
    split
    next h =>
      rw [beq_iff_eq] at h
      have e := mixed_cell p k
      simp only [h] at e
      simp only [List.map_cons,List.sum_cons]
      exact ⟨fun ho => by have := e.1 ho; have := ih.1 ho; omega,
        fun hn => by have := e.2 hn; have := ih.2 hn; omega⟩
    next => exact ih

#print axioms mixed_cell
#print axioms mixed_row

end Paired.Band
