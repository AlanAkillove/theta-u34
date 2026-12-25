import RowInterior
namespace Paired.Band
open Central

/-- The two existing interfaces agree on every translate, including
those off the homogeneous diagonal. The coefficient index is signed. -/
def Models (f : Test) (k d : Nat) (r : Central.Row) :=
  ∀ x y, f x y =
    if x+y+d=2*(k+1) then delta r ((k:Int)+1-x) else 0

theorem models_chain (k n : Nat) : Models (line n (test k)) k n (chain n) := by
  intro x y
  rw [evaluate]
  unfold delta chain
  by_cases e : x+y+n = 2*(k+1)
  · rw [if_pos e]
    congr 1 <;> split <;> split <;> omega
  · rw [if_neg e, if_neg (by omega),if_neg (by omega)]; rfl

theorem Models.extend_line {f : Test} {k d : Nat} {r : Central.Row}
    (h : Models f k d r) (n : Nat) : Models (line n f) k (d+n) (extend n r) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x y
    rw [last, ih, h]
    by_cases e : x+y+(d+(n+1))=2*(k+1)
    · rw [if_pos e, if_pos (by omega), if_pos (by omega)]
      simp only [delta,extend,Int.natCast_add,Int.natCast_one]
      rw [show (k:Int)+1-x-1-n-1 = (k:Int)+1-x-n-1-1 by omega,
        show (k:Int)+1-((x:Int)+n+1) = (k:Int)+1-x-n-1 by omega]
      omega
    · rw [if_neg e, if_neg (by omega), if_neg (by omega)]
      rfl

def three (a b c k : Nat) := line c (line b (line a (test k)))

theorem models_three (a b c k : Nat) :
    Models (three a b c k) k (a+b+c) (triple a b c) :=
  ((models_chain k a).extend_line b).extend_line c

theorem models_ends (a b c k x r : Nat) :
    three a b c k (x+r) x + three a b c k x (x+r) =
    if 2*x+(a+b+c+r)=2*(k+1) then
      delta (ends r (triple a b c)) ((k:Int)+1-x) else 0 := by
  rw [models_three, models_three]
  by_cases e : 2*x+(a+b+c+r)=2*(k+1)
  · rw [if_pos e, if_pos (by omega), if_pos (by omega)]
    simp only [delta, ends, Int.natCast_add]
    rw [show (k:Int)+1-x-1-r = (k:Int)+1-((x:Int)+r)-1 by omega,
      show (k:Int)+1-x-r = (k:Int)+1-((x:Int)+r) by omega]
    omega
  · rw [if_neg e, if_neg (by omega), if_neg (by omega)]
    rfl

def orientedValue (a b c k x e m : Nat) :=
  three a b c k (x+e) (x+m) + three a b c k (x+m) (x+e)

def restored (a b c k x w : Nat) :=
  line w (three a b c k) (x+1) (x+1)

/-- A loss in a translated orbit identifies a donor at the same
global index. If the donor is simple, the endpoint takes half the length. -/
theorem shifted_recovery (a b c k x w u v z : Nat) (lim : u+v+z ≤ 3)
    (neg : orientedValue a b c k x (w+2) (u+v+z) < 0) :
    orientedValue a b c k x (w+2) (u+v+z) = -1 ∧
    1 ≤ restored (a+u) (b+v) (c+z) k x w ∧
    (restored (a+u) (b+v) (c+z) k x w = 1 → (a+u)+(b+v)+(c+z) = w) := by
  let m := u+v+z
  let e := w+2
  let s := x+min m e
  let r := max m e - min m e
  have eq : orientedValue a b c k x (w+2) (u+v+z) =
      three a b c k (s+r) s + three a b c k s (s+r) := by
    unfold orientedValue
    by_cases h : m ≤ e
    · rw [show s+r=x+(w+2) by omega,show s=x+(u+v+z) by omega]
    · rw [show s+r=x+(u+v+z) by omega,show s=x+(w+2) by omega,Int.add_comm]
  rw [eq, models_ends] at neg ⊢
  split at neg
  next deg =>
    rw [if_pos deg]
    let j := k+1-s
    rw [show (k:Int)+1-s = (j:Int) by omega] at neg ⊢
    obtain ⟨hr,_,drop,gain,half⟩ := central_recovery a b c r j u v z (by omega) neg
    rw [show r+u+v+z-2=w by omega] at gain
    unfold restored
    rw [(models_three _ _ _ _).extend_line w, if_pos (by omega),
        show (k:Int)+1-↑(x+1:Nat) = ((j+u+v+z-1:Nat):Int) by omega, gain]
    exact ⟨drop,by omega,fun h => by have := half (by omega); omega⟩
  next => omega

#print axioms shifted_recovery

end Paired.Band
