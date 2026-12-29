import Phase
namespace Paired.Band.Critical.Ray

/-- Sixteen times the squared area, expressed in the squared side lengths. -/
def heron (x y z : Int) := 4*y*z-(x-y-z)^2

theorem factors (a b c : Int) :
    heron (a^2) (b^2) (c^2) = (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) := by
  unfold heron; grind

/-- sqrt(x) ≤ sqrt(y)+sqrt(z), with no real arithmetic. -/
def side (x y z : Int) := x≤y+z ∨ (x-y-z)^2≤4*y*z
def triangle (x y z : Int) := side x y z ∧ side y z x ∧ side z x y

theorem rotate (x y z : Int) : heron x y z=heron y z x := by unfold heron; grind

theorem area (x y z : Int) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    triangle x y z ↔ 0≤heron x y z := by
  have aux (l m n : Int) (hm : 0≤m) (hn : 0≤n) (lm : m≤l) (ln : n≤l)
      (h : side l m n) : 0≤heron l m n := by
    unfold heron
    rcases h with h|h
    · have a := Int.mul_le_mul_of_nonneg_right (show m+n-l≤m by omega)
        (show 0≤m+n-l by omega)
      have b := Int.mul_le_mul_of_nonneg_left (show m+n-l≤n by omega) hm
      have := Int.mul_nonneg hm hn
      grind
    · omega
  have e := rotate x y z
  have g := rotate y z x
  constructor
  · rintro ⟨a,b,c⟩
    by_cases h : x≤y
    · by_cases t : y≤z
      · rw [e,g]; exact aux z x y hx hy (by omega) t c
      · rw [e]; exact aux y z x hz hx (by omega) h b
    · by_cases t : x≤z
      · rw [e,g]; exact aux z x y hx hy t (by omega) c
      · exact aux x y z hy hz (by omega) (by omega) a
  · unfold triangle side heron at *
    omega

theorem balance_area (i j k : Int) :
    4*(i+j+k)*(i*j*k)-(i*j+i*k+j*k)^2=heron (j*k) (i*k) (i*j) := by
  unfold heron; grind

theorem triangle_iff (i j k : Nat) :
    triangle (↑(j*k:Nat)) (↑(i*k:Nat)) (↑(i*j:Nat)) ↔ Balanced i j k := by
  rw [area _ _ _ (by omega) (by omega) (by omega)]
  unfold Balanced
  rw [← Int.ofNat_le]
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow,← balance_area]
  change 0≤4*((i:Int)+j+k)*(i*j*k)-(i*j+i*k+j*k)^2 ↔ _
  simp

theorem triangle_cut (i j k d : Nat) (hi : 0<i) (hj : 0<j) (hk : 0<k) (hd : 0<d)
    (h : triangle (↑(j*k:Nat)) (↑(i*k:Nat)) (↑(i*j:Nat))) : OneCut i j k d :=
  ray_threshold i j k d hi hj hk hd ((triangle_iff i j k).mp h)

#print axioms triangle_iff
#print axioms triangle_cut
end Paired.Band.Critical.Ray
