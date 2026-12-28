import Reserve
namespace Paired.Band

abbrev Axis := Nat × Nat
def takeAt (a : Axis) := slice a.1 a.2
def lowAt (a : Axis) := a.2=a.1
def highAt (a : Axis) := a.2=a.1+1

theorem sum_zero_map {A : Type} (xs : List A) : (xs.map (fun _ => (0:Int))).sum = 0 := by
  induction xs <;> simp_all

theorem sum_if {A : Type} (xs : List A) (P : Prop) [Decidable P] (f : A → Int) :
    total xs (fun x => if P then f x else 0) = if P then total xs f else 0 := by
  by_cases h : P
  · simp [h]
  · simp [h,total,sum_zero_map]

theorem at_zero (a : Axis) : takeAt a (fun _ => 0) = 0 := by simp [takeAt,slice,total,sum_zero_map]
theorem at_if (a : Axis) (P : Prop) [Decidable P] (f : Packet → Int) :
    takeAt a (fun p => if P then f p else 0) = if P then takeAt a f else 0 := by
  by_cases h : P <;> simp [h,at_zero]

theorem at_ex (a b : Axis) (f : Packet → Packet → Int) :
    takeAt a (fun p => takeAt b (f p)) = takeAt b (fun q => takeAt a (fun p => f p q)) := by
  unfold takeAt slice
  simp only [← sum_if]
  unfold total
  rw [swap_sum]
  congr 1
  apply List.map_congr_left
  intro q _
  congr 1
  apply List.map_congr_left
  intro p _
  split <;> split <;> rfl

theorem at_add (a : Axis) (f g : Packet → Int) :
    takeAt a (fun p => f p + g p) = takeAt a f + takeAt a g := by
  unfold takeAt slice total
  induction packets a.1 with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    split <;> omega

theorem at_scale (a : Axis) (n : Int) (f : Packet → Int) :
    takeAt a (fun p => n * f p) = n * takeAt a f := by
  unfold takeAt slice total
  induction packets a.1 with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
    split <;> simp

theorem at_pos (a : Axis) (f : Packet → Int) (h : ∀ p, degree p=a.2 → 0 ≤ f p) :
    0 ≤ takeAt a f := by
  apply total_pos
  intro p
  split
  · exact h _ ‹_›
  · exact Int.le_refl _

theorem at_tip (a : Axis) (l : Bool) (f : Packet → Int)
    (h : ∀ p, tipAt p l = none → f p = 0) :
    takeAt a f = if a.2=a.1+l.toNat then f (if l then .high a.1 else .low a.1) else 0 := by
  have z : total ((core a.1).map Packet.inner) (fun p => if degree p=a.2 then f p else 0) = 0 := by
    induction core a.1 with
    | nil => rfl
    | cons p ps ih =>
      unfold total at *
      rw [List.map_cons,List.map_cons,List.sum_cons,ih,h _ rfl]
      simp
  unfold takeAt slice packets total
  unfold total at z
  rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,z]
  cases l
  · rw [h (.high _) rfl]; simp [degree,eq_comm]
  · rw [h (.low _) rfl]; simp [degree,eq_comm]

abbrev Kernel := Packet → Packet → Packet → Packet → Int
def quad (a b c d : Axis) (f : Kernel) :=
  takeAt a fun u => takeAt b fun v => takeAt c fun w => takeAt d (fun z => f u v w z)
def funds (k : Nat) (a b c d : Axis) :=
  quad a b c d fun u v w z => income u v w z k
def edge (k : Nat) (l : Bool) (a b c d : Axis) := quad a b c d (bothPair k l)

theorem edge_tips (k : Nat) (l : Bool) (a b c d : Axis) :
    edge k l a b c d =
      if a.2=a.1+l.toNat ∧ b.2=b.1+l.toNat then
        takeAt c fun w => takeAt d (bothPair k l (if l then .high a.1 else .low a.1)
          (if l then .high b.1 else .low b.1) w)
      else 0 := by
  have no (u v w z : Packet) (e : tipAt u l = none ∨ tipAt v l = none) :
      bothPair k l u v w z = 0 := by
    rw [bothPair,pair_tips,pair_tips]
    rcases e with h|h <;> rw [h]
    · cases tipAt v l <;> rfl
    · cases tipAt u l <;> rfl
  unfold edge quad
  rw [at_tip a l]
  · split
    next h =>
      rw [at_tip b l]
      · simp [h]
      · intro p hp
        have e (u w : Packet) : bothPair k l u p w = fun _ => 0 := funext fun z => no _ _ _ _ (.inr hp)
        simp only [e,at_zero]
    next h => simp [h]
  · intro p hp
    simp only [show ∀ v w z, bothPair k l p v w z = 0 from fun v w z => no _ _ _ _ (.inl hp),at_zero]

end Paired.Band
