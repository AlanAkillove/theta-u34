import DirectPowers
import UniformTools
namespace Paired.Band.Theta.Many

theorem scale_box (ns : List Nat) (c : Nat) (f : List Nat → Nat) :
    box ns (fun xs => c*f xs) = c*box ns f := by
  induction ns generalizing f with
  | nil => rfl
  | cons m ms ih =>
    rw [box,box]
    rw [Nat.mul_comm c,← bin_mul]
    apply congrArg (bin m)
    funext x
    rw [ih (fun xs => f (x::xs)),Nat.mul_comm]

theorem scale_bin (n c : Nat) (f : Nat → Nat) :
    bin n (fun k => c*f k) = c*bin n f := by
  simp only [Nat.mul_comm c,bin_mul]

theorem swap (ls : List Nat) (n : Nat) (f : List Nat → Nat → Nat) :
    box ls (fun l => bin n (f l)) = bin n (fun x => box ls (fun l => f l x)) := by
  induction n generalizing f with
  | zero => simp [bin,Paired.total,choose]
  | succ n ih =>
    simp only [bin_succ,box_add]
    rw [ih f,ih (fun l x => f l (x+1))]

/-- Sum a contribution over marked positions with a prefix accumulator. -/
abbrev Charge := List Nat → Nat → List Nat → Nat

def scan (F : Charge) (l : List Nat) : List Nat → Nat
  | [] => 0
  | x::r => F l x r + scan F (l++[x]) r

theorem scan_le (F G : Charge) (l r : List Nat)
    (h : ∀ a x b, l++r=a++x::b → F a x b≤G a x b) :
    scan F l r≤scan G l r := by
  induction r generalizing l with
  | nil => exact Nat.le_refl _
  | cons x r ih =>
    rw [scan,scan]
    exact Nat.add_le_add (h l x r rfl) (ih _ (fun a y b e => h a y b (by simpa using e)))

theorem integrated (F G : Charge) (ls rs : List Nat)
    (pos : ∀ n ∈ ls++rs, 0<n)
    (local_le : ∀ as bs : List Nat, (∀ n ∈ as++bs, 0<n) → ∀ x,
      box as (fun a => box bs (F a x)) ≤ box as (fun a => box bs (G a x))) :
    box ls (fun l => box rs (scan F l)) ≤ box ls (fun l => box rs (scan G l)) := by
  induction rs generalizing ls with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    have step (D : Charge) :
        box ls (fun l => box (n::ns) (scan D l)) =
        bin n (fun x => box ls (fun l => box ns (D l x))) +
        box (ls++[n]) (fun l => box ns (scan D l)) := by
      rw [split_box]
      simp only [box,scan,box_add,bin_add]
      rw [swap ls n (fun l x => box ns (D l x))]
    rw [step,step]
    apply Nat.add_le_add
    · apply bin_mono
      apply local_le
      intro x hx
      apply pos x
      simp at hx ⊢; grind
    · exact ih _ (by simpa using pos)

def incoming (f : List Nat → Nat) : Charge := fun l x r => x*f (l++(x-1)::r)
def target (f : List Nat → Nat) : Charge := fun l x r => x*f (l++x::r)

theorem target_sum (f : List Nat → Nat) (l r : List Nat) :
    scan (target f) l r=r.sum*f (l++r) := by
  induction r generalizing l with
  | nil => simp [scan]
  | cons x r ih => simp [scan,target,ih,Nat.add_mul]

theorem marked_bin (n : Nat) (f : Nat → Nat) :
    bin n (fun k => k*f k)+bin n (fun k => k*f (k-1))=n*bin n f := by
  induction n generalizing f with
  | zero => simp [bin,Paired.total,choose]
  | succ n ih =>
    have h := ih (fun k => f (k+1))
    have e : (fun k => k*f (k-1+1)) = (fun k => k*f k) := by
      funext k; cases k <;> simp
    rw [e] at h
    rw [bin_succ,bin_succ n (fun k => k*f (k-1)),bin_succ n f]
    simp only [Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel,bin_add,Nat.mul_add]
    have := ih f
    omega

theorem mass (ns : List Nat) (f : List Nat → Nat) :
    box ns (fun xs => xs.sum*f xs)+box ns (scan (incoming f) [])=ns.sum*box ns f := by
  induction ns generalizing f with
  | nil => simp [box,scan]
  | cons n ns ih =>
    have shift (x : Nat) (l r : List Nat) :
        scan (incoming f) (x::l) r=scan (incoming (fun a => f (x::a))) l r := by
      induction r generalizing l with
      | nil => rfl
      | cons y r step => simp [scan,incoming,step]
    let a := fun x => box ns (fun xs => f (x::xs))
    have b := marked_bin n a
    have c : bin n (fun x => box ns (fun xs => xs.sum*f (x::xs)))+
        bin n (fun x => box ns (scan (incoming (fun r => f (x::r))) [])) =
        ns.sum*bin n a := by
      rw [← bin_add,← scale_bin]
      apply congrArg (bin _)
      funext x
      exact ih (fun r => f (x::r))
    simp only [box,scan,List.sum_cons,Nat.add_mul,box_add,scale_box,bin_add,List.nil_append,
      shift,incoming] at *
    unfold a at *
    omega

#print axioms mass
end Paired.Band.Theta.Many
