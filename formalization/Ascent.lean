import Chord
namespace Paired.Band.Critical.Ray

def Tail (f : Int → Int) := ∀ b : Int, ∃ n : Nat, ∀ x : Nat, n≤x → f x<b

theorem horner_tail (c : Int) {f : Int → Int}
    (h : ∃ n : Nat, ∀ x : Nat, n≤x → f x<0) : Tail (fun x => c+x*f x) := by
  obtain ⟨n,e⟩ := h
  intro b
  refine ⟨n+(c-b).toNat+1,?_⟩
  intro x hx
  have m := Int.mul_le_mul_of_nonneg_left (show f x≤ -1 by have := e x (by omega); omega)
    (Int.natCast_nonneg x)
  dsimp only
  rw [Int.mul_neg,Int.mul_one] at m
  omega

theorem shape_tail (f : Int → Int) (hf : Shape f) : Tail f := by
  obtain ⟨p,q,u,v,w,t,l,m,n,z,hz,e⟩ := hf
  rw [funext e]
  have last : Tail (fun x : Int => n-x*z) := by
    simp only [Int.sub_eq_add_neg,← Int.mul_neg]
    exact horner_tail n (f:=fun _ => -z) ⟨0,fun _ _ => by omega⟩
  have lift (a : Int) {g : Int → Int} (h : Tail g) : Tail (fun x => a+x*g x) :=
    horner_tail a (h 0)
  exact lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ (lift _ last)))))))

def Up (f : Int → Int) (i : Nat) :=
  f i*(↑(i+1:Nat):Int)^6 < f (↑(i+1:Nat))*(i:Int)^6

def Down (f : Int → Int) (i j : Nat) := f j*(i:Int)^6 ≤ f i*(j:Int)^6

theorem chain (f : Int → Int) (p q : Nat) (hp : 0<p) (pq : p≤q)
    (h : ∀ j, p≤j → j<q → ¬Up f j) : Down f p q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le pq
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    let q := p+k
    have pq : p≤q := by unfold q; omega
    have e := ih pq (fun j hj hq => h j hj (by omega))
    have t := Int.le_of_not_gt (h q pq (by omega))
    unfold Down at *
    have a := Int.mul_le_mul_of_nonneg_right e
      (Int.pow_nonneg (m:=6) (Int.natCast_nonneg (q+1)))
    have b := Int.mul_le_mul_of_nonneg_right t
      (Int.pow_nonneg (m:=6) (Int.natCast_nonneg p))
    apply Int.le_of_mul_le_mul_right _ (Int.pow_pos (m:=6) (show (0:Int)<q by omega))
    grind

theorem stop (f : Int → Int) (hf : Shape f) (p : Nat) (hp : 0<p) :
    ∃ q, p≤q ∧ ¬Up f q := by
  let r := min (f p) 0
  have e := affine f hf 1 r 0 (by decide)
  obtain ⟨n,h⟩ := shape_tail _ e 0
  apply Classical.byContradiction
  intro bad
  have lower (j : Nat) (hj : p≤j) : r*(j:Int)^6≤f j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    induction k with
    | zero =>
      rw [Nat.add_zero]
      have b : (1:Int)≤(p:Int)^6 := Int.pow_pos (by omega)
      have := Int.mul_le_mul_of_nonpos_left (show r≤0 by unfold r; omega) b
      have : r≤f p := by unfold r; omega
      omega
    | succ k ih =>
      let j := p+k
      have hj : p≤j := by unfold j; omega
      have u : Up f j := Classical.byContradiction (fun a => bad ⟨j,hj,a⟩)
      unfold Up at u
      have v := Int.mul_le_mul_of_nonneg_right (ih hj)
        (Int.pow_nonneg (m:=6) (Int.natCast_nonneg (j+1)))
      apply Int.le_of_mul_le_mul_right _ (Int.pow_pos (m:=6) (show (0:Int)<j by omega))
      grind
  have t := h (n+p) (by omega)
  simp only [Int.one_mul,Int.zero_mul,Int.add_zero] at t
  have := lower (n+p) (by omega)
  omega

/-- [p,q) is exactly the interval of positive normalized differences.
The empty interval is represented by p=q=1. -/
def Ramp (f : Int → Int) (p q : Nat) :=
  0<p ∧ p≤q ∧ ∀ j : Nat, 0<j → (Up f j ↔ p≤j ∧ j<q)

theorem ramp_exists (f : Int → Int) (hf : Shape f) : ∃ p q, Ramp f p q := by
  by_cases h : ∃ i : Nat, 0<i ∧ Up f i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨p,⟨hp,hp'⟩,pre⟩ := first_true (fun x => 0<x ∧ Up f x) i hi
    obtain ⟨m,hm⟩ := stop f hf p hp
    obtain ⟨q,⟨pq,flat⟩,mid⟩ := first_true (fun x => p≤x ∧ ¬Up f x) m hm
    have lt : p<q := by
      by_cases a : p=q
      · subst q; contradiction
      omega
    have a : Up f (q-1) := Classical.byContradiction (fun e =>
      mid (q-1) (by omega) ⟨by omega,e⟩)
    unfold Up at a
    rw [show q-1+1=q by omega] at a
    refine ⟨p,q,hp,pq,?_⟩
    intro j hj
    constructor
    · intro u
      refine ⟨Nat.le_of_not_gt (fun e => pre j e ⟨hj,u⟩),?_⟩
      apply Nat.lt_of_not_ge
      intro le
      obtain ⟨k,⟨hk,up⟩,before⟩ := first_true (fun x => q≤x ∧ Up f x) j ⟨le,u⟩
      have l : q<k := by
        by_cases b : q=k
        · subst k; contradiction
        omega
      have d := chain f q k (by omega) hk (fun x hx hlt v => before x hlt ⟨hx,v⟩)
      exact chord f hf (↑(q-1:Nat)) q k (↑(k+1:Nat)) (by omega) (by omega)
        (by omega) (by omega) a d up
    · rintro ⟨lo,high⟩
      exact Classical.byContradiction (fun no => mid j high ⟨lo,no⟩)
  · refine ⟨1,1,by decide,by decide,?_⟩
    intro j hj
    exact ⟨fun up => False.elim (h ⟨j,hj,up⟩),fun t => by omega⟩

#print axioms ramp_exists
end Paired.Band.Critical.Ray
