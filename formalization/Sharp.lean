import Barriers
namespace Paired.Band.Critical

theorem bracket_le (m : Nat) (hm : 0<m) (z : Int) (hz : 0≤z) :
    cubic z m≤0 ↔ z≤rootFloor m := by
  obtain ⟨a,b⟩ := floor_spec m hm
  constructor
  · intro h
    apply Int.le_of_not_gt
    intro t
    have := cubic_above _ z m (by omega) (by omega) (by omega) b
    omega
  · intro h
    apply Int.le_of_not_gt
    intro t
    have := cubic_above _ (rootFloor m) m hz h (by omega) t
    omega

theorem thirds (d : Nat) (hd : 3≤d) :
    rootFloor (3*d)+47≤3*threshold d ∧ 3*threshold d≤rootFloor (3*d)+50 := by
  have g := growth d (by omega)
  have r := floor_range d (by omega)
  have b := floor_range (3*d) (by omega)
  have t := (threshold_spec d (by omega)).2
  have e : 3*((↑(d-1:Nat):Int)+1)=↑(3*d:Nat) := by omega
  constructor
  · have p := (t (threshold d) (by omega)).mpr (by omega)
    have q := score_gap (threshold d) d (by omega) (by omega)
    have l := barrier43 ((threshold d:Int)-1) (d-1) (by omega) (by omega) (by omega)
    rw [e] at l
    have := bracket_le (3*d) (by omega) (3*((threshold d:Int)-1)-43) (by omega)
    omega
  · by_cases h : threshold d≤8*d+16
    · omega
    have p := t (threshold d-1) (by omega)
    have q := score_gap (threshold d-1) d (by omega) (by omega)
    have l := barrier44 ((↑(threshold d-1:Nat):Int)-1) (d-1) (by omega) (by omega) (by omega)
    rw [e] at l
    have := (bracket_le (3*d) (by omega) _ (by omega)).mp l
    omega

theorem dilate (m n : Nat) (hm : 0<m) (hn : 0<n) :
    rootFloor m*n≤rootFloor (m*n) ∧ rootFloor (m*n)<(rootFloor m+1)*n := by
  have a := floor_compare m (m*n) hm (by exact Nat.mul_pos hm hn)
  have b := floor_compare (m*n) m (Nat.mul_pos hm hn) hm
  rw [Nat.mul_left_comm] at a
  rw [Nat.mul_comm (rootFloor (m*n)+1)] at a
  rw [Nat.mul_left_comm (rootFloor m+1),Nat.mul_comm (rootFloor (m*n))] at b
  exact ⟨Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left a),Nat.lt_of_mul_lt_mul_left b⟩

theorem third_step (d : Nat) (hd : 0<d) :
    rootFloor (3*d)+25≤rootFloor (3*(d+1)) ∧ rootFloor (3*(d+1))≤rootFloor (3*d)+26 := by
  have h := dilate 3 d (by decide) hd
  have c : rootFloor 3=25 := by
    have l := (bracket_le 3 (by decide) 25 (by decide)).mp (by decide)
    have u := bracket_le 3 (by decide) 26 (by decide)
    have : ¬cubic 26 (↑(3:Nat))≤0 := by decide
    omega
  rw [c] at h
  have a := floor_compare (3*d) (3*(d+1)) (by omega) (by omega)
  have b := floor_compare (3*(d+1)) (3*d) (by omega) (by omega)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (rootFloor (3*(d+1))+1)] at a
  rw [Nat.mul_left_comm,Nat.mul_left_comm (rootFloor (3*d)+1)] at b
  have u := Nat.lt_of_mul_lt_mul_left a
  have v := Nat.lt_of_mul_lt_mul_left b
  rw [Nat.mul_succ,Nat.add_mul] at u
  rw [Nat.mul_succ (rootFloor (3*d)+1),Nat.add_mul] at v
  constructor
  · apply Nat.le_of_not_gt
    intro t
    have e := Nat.mul_le_mul_right d (show rootFloor (3*(d+1))+1≤rootFloor (3*d)+25 by omega)
    rw [Nat.add_mul,Nat.add_mul] at e
    omega
  · apply Nat.le_of_not_gt
    intro t
    have e := Nat.mul_le_mul_right d (show rootFloor (3*d)+27≤rootFloor (3*(d+1)) by omega)
    rw [Nat.add_mul] at e
    omega

theorem sharp_step (d : Nat) (hd : 3≤d) :
    threshold (d+1)=threshold d+8 ∨ threshold (d+1)=threshold d+9 := by
  have := thirds d hd
  have := thirds (d+1) (by omega)
  have := third_step d (by omega)
  omega

theorem offsets (d : Nat) (hd : 3≤d) :
    threshold d=rootFloor d+16 ∨ threshold d=rootFloor d+17 := by
  have h := dilate d 3 (by omega) (by decide)
  rw [Nat.mul_comm d 3] at h
  have := thirds d hd
  omega

#print axioms thirds
#print axioms sharp_step
#print axioms offsets
end Paired.Band.Critical
