import Completion
namespace Paired.Band.Theta.Many

def thresholdOf (xs : List Nat) := if support xs=xs.length then 2 else 3

theorem can_remove (a b : List Nat) (x j : Nat)
    (hx : thresholdOf (a++x::b)≤x) (h : mark (j+1) (a++x::b)=1) :
    mark j (a++(x-1)::b)=1 := by
  have x2 : 2≤x := by unfold thresholdOf at hx; split at hx <;> omega
  obtain ⟨k,hk⟩ : ∃ k, x=k+2 := ⟨x-2,by omega⟩
  subst x
  simp only [thresholdOf,mark,rk,plus_support,List.length_append,List.length_cons,
    List.sum_append,List.sum_cons,List.mem_append,List.mem_cons,show k+2-1=k+1 by omega] at *
  split at hx <;> split at h <;> split <;> grind

def deletions (j : Nat) : Charge := fun a x b =>
  (if thresholdOf (a++x::b)≤x then x else 0)*mark (j+1) (a++x::b)

theorem del_sum (l r : List Nat) (j : Nat) :
    scan (deletions j) l r = removable (thresholdOf (l++r)) r*mark (j+1) (l++r) := by
  induction r generalizing l with
  | nil => simp [scan,removable]
  | cons x r ih => simp [scan,deletions,removable,ih,Nat.add_mul]

theorem del_le (xs : List Nat) (j : Nat) (two : 2≤xs.length) :
    (j+2-xs.length)*mark (j+1) xs≤scan (incoming (mark j)) [] xs := by
  apply Nat.le_trans (m:=scan (deletions j) [] xs)
  · rw [del_sum,List.nil_append]
    by_cases e : mark (j+1) xs=0
    · simp [e]
    apply Nat.mul_le_mul_right
    unfold mark at e
    split at e
    next h =>
      have := removal_bound xs j h.2 xs.length rfl two
      unfold thresholdOf; omega
    next => contradiction
  · apply scan_le
    intro a x b _
    unfold deletions incoming
    split
    next hx =>
      by_cases h : mark (j+1) (a++x::b)=1
      · rw [can_remove a b x j hx h,h]; exact Nat.le_refl _
      · have z : mark (j+1) (a++x::b)=0 := by unfold mark at *; split <;> grind
        simp [z]
    next => simp

def massAt (ns : List Nat) (j : Nat) :=
  box ns (fun xs => xs.sum*mark j xs)

theorem bounds (ns : List Nat) (j : Nat) :
    j*box ns (mark j)≤massAt ns j ∧ massAt ns j≤(j+(ns.length-1))*box ns (mark j) := by
  unfold massAt
  rw [← scale_box,← scale_box ns (j+(ns.length-1))]
  constructor <;> apply box_mono <;> intro xs e <;> unfold mark rk <;>
    split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega

theorem lower_step (ns : List Nat) (j : Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length)
    (hj : 1≤j) :
    (ns.sum-(j+ns.length-2))*(flats ns (j-1)).length ≤
      (j+ns.length-1)*(flats ns j).length := by
  rw [graphic_box _ pos,graphic_box _ pos]
  have e := mass ns (mark (j-1))
  have h := completion_le ns pos (j-1)
  rw [show j-1+1=j by omega] at h
  have a := (bounds ns (j-1)).2
  have b := (bounds ns j).2
  unfold massAt at a b
  rw [show j-1+(ns.length-1)=j+ns.length-2 by omega] at a
  rw [show j+(ns.length-1)=j+ns.length-1 by omega] at b
  rw [Nat.sub_mul]
  omega

theorem upper_step (ns : List Nat) (j : Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length) :
    (j+2-ns.length)*(flats ns (j+1)).length ≤ (ns.sum-j)*(flats ns j).length := by
  rw [graphic_box _ pos,graphic_box _ pos]
  have e := mass ns (mark j)
  have a := (bounds ns j).1
  unfold massAt at a
  have b := box_mono ns (f:=fun xs => (j+2-ns.length)*mark (j+1) xs)
    (g:=scan (incoming (mark j)) []) (fun xs eq => by rw [← eq]; exact del_le xs j (by omega))
  rw [scale_box] at b
  rw [Nat.sub_mul ns.sum j]
  omega

theorem high_bound (ns : List Nat) (j : Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length)
    (high : ns.length-1≤j) :
    let s := ns.length
    let E := ns.sum
    let h := fun k => (flats ns k).length
    (E-(j+s-2))*(j+2-s)*(h (j-1)*h (j+1)) ≤ (j+s-1)*(E-j)*h j^2 := by
  have a := lower_step ns j pos two (by omega)
  have b := upper_step ns j pos two
  have c := Nat.mul_le_mul a b
  dsimp only
  rw [Nat.pow_two]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using c

theorem available (ns : List Nat) (j : Nat) (two : 2≤ns.length)
    (nonzero : (flats ns (j+1)).length ≠ 0) : j+ns.length≤ns.sum := by
  obtain ⟨F,h⟩ := List.exists_mem_of_ne_nil _ (show flats ns (j+1)≠[] by
    intro e; rw [e] at nonzero; contradiction)
  obtain ⟨e,_,a⟩ := ((flats_spec ns (j+1)).2 F).mp h
  have l : F.length=ns.length := by rw [← e,List.length_map]
  have u : size F=ns.sum := by rw [← e]; rfl
  have := ground_stats F
  unfold corank grank count at a
  omega

theorem high_uniform (ns : List Nat) (j : Nat) (pos : ∀ n ∈ ns, 0<n) (two : 2≤ns.length)
    (high : ns.length-1≤j) :
    let s := ns.length
    let h := fun k => (flats ns k).length
    h (j-1)*h (j+1) ≤ s*(s-1)*h j^2 := by
  dsimp only
  by_cases z : (flats ns (j+1)).length=0
  · simp [z]
  have b := available ns j two z
  let s := ns.length
  let R := ns.sum-(j+s-2)
  let D := j+2-s
  have r : 2≤R := by unfold R s; omega
  have d : 1≤D := by unfold D s; omega
  have t : 2≤s := two
  have p : 2*(ns.sum-j)≤s*R := by
    have eq : ns.sum-j=R+(s-2) := by unfold R s; omega
    rw [eq,show s*R=2*R+(s-2)*R by rw [← Nat.add_mul,show 2+(s-2)=s by omega]]
    have := Nat.mul_le_mul_left (s-2) r
    omega
  have q : j+s-1≤2*(s-1)*D := by
    have a := Nat.mul_le_mul_left (2*s-3) d
    rw [show 2*(s-1)=1+(2*s-3) by omega,Nat.add_mul]
    unfold D at *
    omega
  have e := Nat.mul_le_mul q p
  have g := high_bound ns j pos two high
  dsimp only at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<2)
    (Nat.mul_pos (show 0<R by omega) (show 0<D by omega)))
  have h := Nat.mul_le_mul_right ((flats ns j).length^2) e
  have k := Nat.mul_le_mul_left 2 g
  unfold R D s at *
  clear g e p q
  grind

#print axioms high_uniform
#print axioms lower_step
#print axioms upper_step
#print axioms high_bound
end Paired.Band.Theta.Many
