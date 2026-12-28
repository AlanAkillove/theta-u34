import Rays
namespace Paired.Band.Critical.Ray

def shift (p : Int) (f : Nat → Int) (k : Nat) := f (k+1)-p*f k

theorem descend (p : Int) (hp : 0<p) (f : Nat → Int) (n : Nat) (hn : f n=0)
    (hs : ∀ j, j<n → 0≤shift p f j) : ∀ j, j≤n → f j≤0 := by
  suffices h : ∀ k j : Nat, j+k=n → f j≤0 from fun j hj => h (n-j) j (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j=n := by omega
    subst j; omega
  | succ k ih =>
    intro j hj
    have u := ih (j+1) (by omega)
    have e := hs j (by omega)
    unfold shift at e
    apply Int.le_of_not_gt
    intro t
    have := Int.mul_pos hp t
    omega

def moment (a b c d A B C D : Int) (n : Nat) :=
  -A*a^n+B*b^n-C*c^n+D*d^n

theorem signs (a b c d A B C D : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hd : 0<D) (f : Nat → Int) (ef : f=moment a b c d A B C D)
    (h6 : f 6=0) (h7 : f 7=0) (h8 : f 8=0) :
    (∀ j, j≤8 → f j≤0) ∧ 0<f 9 := by
  let g := shift a f
  let h := shift b g
  have pos (j : Nat) : 0<shift c h j := by
    have e : shift c h j = D*(d-a)*(d-b)*(d-c)*d^j := by
      simp only [h,g,shift,ef,moment,Int.pow_succ]
      grind
    rw [e]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hd (by omega))
      (by omega)) (by omega)) (Int.pow_pos (by omega))
  have g6 : g 6=0 := by simp [g,shift,h6,h7]
  have g7 : g 7=0 := by simp [g,shift,h7,h8]
  have hzero : h 6=0 := by simp [h,shift,g6,g7]
  have e := descend c (by omega) h 6 hzero (fun j _ => Int.le_of_lt (pos j))
  have ge (j : Nat) (hj : j≤7) : 0≤g j := by
    have neg := descend b (by omega) (fun i => -g i) 7 (by simp [g7]) (by
      intro i hi
      have u := e i (by omega)
      change g (i+1)-b*g i≤0 at u
      simp only [shift,Int.mul_neg]
      omega) j hj
    omega
  refine ⟨descend a ha f 8 h8 (fun j hj => ge j (by omega)),?_⟩
  have u := pos 6
  simpa [h,g,shift,h6,h7,h8] using u

def vand (a b c : Int) := (b-a)*(c-a)*(c-b)
theorem vand_pos (a b c : Int) (ab : a<b) (bc : b<c) : 0<vand a b c :=
  Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)

theorem weights (a b c d : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) :
    ∃ A B C D : Int, 0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧
      let f := moment a b c d A B C D
      (∀ j, j≤8 → f j≤0) ∧ f 6=0 ∧ f 7=0 ∧ f 8=0 ∧ 0<f 9 := by
  let w := fun x y z => vand x y z*(x*y*z)^6
  have wp (x y z : Int) (hx : 0<x) (xy : x<y) (yz : y<z) : 0<w x y z :=
    Int.mul_pos (vand_pos _ _ _ xy yz) (Int.pow_pos (Int.mul_pos (Int.mul_pos hx
      (by omega)) (by omega)))
  have p := wp a b c ha hab hbc
  refine ⟨w b c d,w a c d,w a b d,w a b c,wp _ _ _ (by omega) hbc hcd,
    wp _ _ _ ha (by omega) hcd,wp _ _ _ ha hab (by omega),p,?_⟩
  let f := moment a b c d (w b c d) (w a c d) (w a b d) (w a b c)
  have e : f 6=0 ∧ f 7=0 ∧ f 8=0 := by
    unfold f moment w vand
    grind
  have t := signs _ _ _ _ _ _ _ _ ha hab hbc hcd p f rfl e.1 e.2.1 e.2.2
  exact ⟨t.1,e.1,e.2.1,e.2.2,t.2⟩

end Paired.Band.Critical.Ray
