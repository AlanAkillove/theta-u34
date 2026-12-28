import EdgeSets
import BinaryCycle
namespace Paired.Band
namespace Theta

open Classical in
noncomputable def flats (ns : List Nat) (j : Nat) :=
  (masks ns).filter fun F => decide (flat F ∧ corank F=j)

noncomputable def whitney (a b c d j : Nat) := (flats [a,b,c,d] j).length

theorem flats_spec (ns : List Nat) (j : Nat) :
    (flats ns j).Nodup ∧ ∀ F, F ∈ flats ns j ↔ F.map len=ns ∧ flat F ∧ corank F=j := by
  constructor
  · exact List.Pairwise.filter _ (masks_nd ns)
  · intro F; simp [flats,mem_masks]

theorem count_flats (ns : List Nat) (h : ns.length=4) (j : Nat) :
    (flats ns j).length = Paired.total (masks ns) (fun F => hit j (holes F)) := by
  classical
  have e (F : Graph) (hf : F ∈ masks ns) : F.length=4 := by
    rw [← List.length_map (f:=len), (mem_masks _ _).mp hf,h]
  unfold flats
  generalize masks ns = xs at e ⊢
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have z := flat_corank p (e p (by simp)) j
    have t := ih (fun F hf => e F (by simp [hf]))
    unfold Paired.total at *
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    by_cases g : flat p ∧ corank p=j
    · simp [g,hit,z.mp g,Nat.add_comm] at t ⊢; exact t
    · have ne := mt z.mpr g
      simp [g,hit,ne] at t ⊢; exact t

theorem graphic_identity (a b c d j : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    whitney a b c d j = hNat (a,b,c,d) j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [whitney,count_flats _ rfl]
  have step (x : Nat) (ns : List Nat) (f : List Nat → Nat) := masks_total x ns f
  rw [step]
  apply congrArg (bin _)
  funext u
  rw [step _ _ (fun xs => hit j (u::xs))]
  apply congrArg (bin _)
  funext v
  rw [step _ _ (fun xs => hit j (u::v::xs))]
  apply congrArg (bin _)
  funext w
  rw [step _ _ (fun xs => hit j (u::v::w::xs))]
  apply congrArg (bin _)
  funext z
  simp [masks,Paired.total,holes]

/-- Flat counts by corank of the graphic matroid of four internally
disjoint paths. A length-one path is a single labelled edge. -/
theorem graphic_log_concave (a b c d j : Nat)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (hj : 0<j) (hne : j≠2) :
    whitney a b c d (j-1) * whitney a b c d (j+1) ≤ whitney a b c d j ^ 2 := by
  simp only [graphic_identity a b c d _ ha hb hc hd]
  exact log_concave a b c d j hj hne

#print axioms masks_nd
#print axioms flats_spec
#print axioms graphic_identity
#print axioms graphic_log_concave
end Theta
end Paired.Band
