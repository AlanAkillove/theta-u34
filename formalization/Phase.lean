import Ascent
namespace Paired.Band.Critical.Ray

def ReturnAt (f : Int → Int) :=
  ∃ i j : Nat, 0<i ∧ i<j ∧ f i<0 ∧ 0≤f j

theorem falling (f : Int → Int) (p q i j : Nat) (r : Ramp f p q)
    (hi : 0<i) (le : i≤j) (side : j≤p ∨ q≤i) (bad : f i<0) : f j<0 := by
  have t := chain f i j hi le (by
    intro k hk kj h
    have := (r.2.2 k (by omega)).mp h
    omega)
  have u := Int.mul_neg_of_neg_of_pos bad (Int.pow_pos (m:=6) (show (0:Int)<j by omega))
  exact Int.neg_of_mul_neg_left (Int.lt_of_le_of_lt t u) (Int.pow_pos (by omega))

theorem rising (f : Int → Int) (p q i j : Nat) (r : Ramp f p q)
    (hi : p≤i) (le : i≤j) (hj : j≤q) (safe : 0≤f i) : 0≤f j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact safe
  | succ k ih =>
    have h := r.1
    have u := (r.2.2 (i+k) (by omega)).mpr ⟨by omega,by omega⟩
    have a := Int.mul_nonneg (ih (by omega)) (Int.pow_nonneg (m:=6) (Int.natCast_nonneg (i+k+1)))
    exact Int.le_of_lt (Int.pos_of_mul_pos_left (Int.lt_of_le_of_lt a u) (Int.pow_pos (by omega)))

theorem return_iff (f : Int → Int) (p q : Nat) (r : Ramp f p q) :
    ReturnAt f ↔ f p<0 ∧ 0≤f q := by
  have hp := r.1
  have pq := r.2.1
  constructor
  · rintro ⟨i,j,hi,ij,bad,good⟩
    have iq : i<q := Nat.lt_of_not_ge (fun h =>
      Int.not_lt_of_ge good (falling f p q i j r hi (by omega) (.inr h) bad))
    have pj : p<j := Nat.lt_of_not_ge (fun h =>
      Int.not_lt_of_ge good (falling f p q i j r hi (by omega) (.inl h) bad))
    constructor
    · by_cases h : i≤p
      · exact falling f p q i p r hi h (.inl (by omega)) bad
      exact Int.lt_of_not_ge (fun a => Int.not_lt_of_ge
        (rising f p q p i r (by omega) (by omega) (by omega) a) bad)
    · by_cases h : j≤q
      · exact rising f p q j q r (by omega) h (by omega) good
      exact Int.le_of_not_gt (fun a => Int.not_lt_of_ge good
        (falling f p q q j r (by omega) (by omega) (.inr (by omega)) a))
  · rintro ⟨a,b⟩
    have ne : p≠q := by intro t; subst q; omega
    exact ⟨p,q,hp,by omega,a,b⟩

def profile (i j k d : Nat) :=
  model (↑(i+j+k:Nat)) (↑(i*j+i*k+j*k:Nat)) (↑(i*j*k:Nat)) (↑(d-1:Nat))

theorem profile_shape (i j k d : Nat) (hi : 0<i) (hj : 0<j) (hk : 0<k) :
    Shape (profile i j k d) := by
  obtain ⟨ha,hb,hc⟩ := newton i j k
  exact unrestricted _ _ _ _ _ _ _ (Nat.sub_add_cancel ha) (Nat.sub_add_cancel hb)
    (Nat.sub_add_cancel hc) (Nat.mul_pos (Nat.mul_pos hi hj) hk)

theorem profile_eq (i j k d x : Nat) (hd : 0<d) :
    576*gap (i*x+1) (j*x+1) (k*x+1) d = profile i j k d x := by
  cases d with
  | zero => omega
  | succ d => exact ray_eq i j k d x

def OneCut (i j k d : Nat) :=
  Unique fun t => 0<t ∧ ∀ x : Nat, 0<x →
    (gap (i*x+1) (j*x+1) (k*x+1) d<0 ↔ t≤x)

def Three (i j k d : Nat) :=
  ∃ a b c e : Nat, 0<a ∧ a<b ∧ b<c ∧ c<e ∧
    0≤gap (i*a+1) (j*a+1) (k*a+1) d ∧ gap (i*b+1) (j*b+1) (k*b+1) d<0 ∧
    0≤gap (i*c+1) (j*c+1) (k*c+1) d ∧ gap (i*e+1) (j*e+1) (k*e+1) d<0

theorem phase_test (i j k d p q : Nat) (hi : 0<i) (hj : 0<j) (hk : 0<k) (hd : 0<d)
    (r : Ramp (profile i j k d) p q) :
    let f := profile i j k d
    (OneCut i j k d ↔ 0≤f p ∨ f q<0) ∧
    (Three i j k d ↔ 0≤f 1 ∧ f p<0 ∧ 0≤f q) := by
  let f := profile i j k d
  have eq (x : Nat) := profile_eq i j k d x hd
  have spec (x : Nat) : gap (i*x+1) (j*x+1) (k*x+1) d<0 ↔ f x<0 := by
    have := eq x; unfold f; omega
  have ok (x : Nat) : 0≤gap (i*x+1) (j*x+1) (k*x+1) d ↔ 0≤f x := by
    have := eq x; unfold f; omega
  obtain ⟨n,endneg⟩ := shape_tail f (profile_shape i j k d hi hj hk) 0
  have ret := return_iff f p q r
  change (OneCut i j k d ↔ 0≤f p ∨ f q<0) ∧ (Three i j k d ↔ 0≤f 1 ∧ f p<0 ∧ 0≤f q)
  simp only [OneCut,Three,spec,ok]
  constructor
  · constructor
    · rintro ⟨t,⟨_,h⟩,_⟩
      have a := h p r.1
      have b := h q (Nat.lt_of_lt_of_le r.1 r.2.1)
      have := r.2.1
      omega
    · intro h
      have no : ¬ReturnAt f := by rw [ret]; omega
      obtain ⟨t,⟨ht,bad⟩,pre⟩ := first_true (fun x => 0<x ∧ f x<0)
        (n+1) ⟨by omega,endneg _ (by omega)⟩
      have e (x : Nat) (hx : 0<x) : f x<0 ↔ t≤x := by
        constructor
        · exact fun b => Nat.le_of_not_gt (fun l => pre x l ⟨hx,b⟩)
        · intro l
          by_cases a : t=x
          · subst x; exact bad
          exact Int.lt_of_not_ge (fun u => no ⟨t,x,ht,by omega,bad,u⟩)
      refine ⟨t,⟨ht,e⟩,?_⟩
      rintro m ⟨hm,g⟩
      exact Nat.le_antisymm ((g t ht).mp bad) ((e m hm).mp ((g m hm).mpr (by omega)))
  · constructor
    · rintro ⟨a,b,c,e,ha,ab,bc,_,u,v,w,_⟩
      refine ⟨?_,ret.mp ⟨b,c,by omega,bc,v,w⟩⟩
      apply Int.le_of_not_gt
      intro t
      by_cases l : a=1
      · subst a; simpa using Int.not_lt_of_ge u t
      have bad := three_changes f (profile_shape i j k d hi hj hk) 1 a b c
        (by decide) (by omega) (by omega) (by omega) t u v
      omega
    · rintro ⟨u,v,w⟩
      have hp := r.1
      have hq := r.2.1
      have h : p≠1 := by intro l; subst p; simpa using Int.not_lt_of_ge u v
      have g : p≠q := by intro l; subst q; omega
      exact ⟨1,p,q,n+q+1,by decide,by omega,by omega,by omega,by simpa using u,v,w,
        endneg _ (by omega)⟩

#print axioms phase_test
end Paired.Band.Critical.Ray
