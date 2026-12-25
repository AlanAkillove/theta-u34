import BoundaryChains
namespace Central

/-- Contributions have a common denominator cleared. Each entry records
the endpoint's length and the amount of its central deficit. -/
structure Charge where
  width : Nat
  cost : Nat

def widths (cs : List Charge) := (cs.map Charge.width).sum
def costs (cs : List Charge) := (cs.map Charge.cost).sum

theorem cost_bound (cs : List Charge) (W : Nat)
    (h : ∀ z ∈ cs, 3*z.cost ≤ W) :
    3*costs cs ≤ cs.length*W := by
  induction cs with
  | nil => simp [costs]
  | cons z cs ih =>
    have a := h z (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem z hy))
    simp only [costs, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul] at *
    omega

theorem halved (cs : List Charge) (S : Nat)
    (h : ∀ z ∈ cs, 2*z.width = S) :
    2*widths cs = cs.length*S := by
  induction cs with
  | nil => simp [widths]
  | cons z cs ih =>
    have a := h z (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem z hy))
    simp only [widths, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul] at *
    omega

/-- Only charging endpoints are listed. Distinctness is used via
the length cap and the bound on their combined width. -/
theorem mixed_budget (cs : List Charge) (S W D : Nat)
    (cap : cs.length ≤ 4) (sub : widths cs ≤ S)
    (charge : ∀ z ∈ cs, 0 < D ∧ 0 < z.width ∧ 3*z.cost ≤ W ∧
        (D = 1 → 2*z.width = S)) :
    3*costs cs ≤ 2*(W*D) := by
  have b := cost_bound cs W (fun z hz => (charge z hz).2.2.1)
  cases cs with
  | nil => simp [costs]
  | cons z cs =>
    obtain ⟨hd,hw,_,eq⟩ := charge z (by simp)
    by_cases h : D = 1
    · have p := halved (z::cs) S (fun y hy => (charge y hy).2.2.2 h)
      have hs := eq h
      have lim : (z::cs).length ≤ 2 := by
        apply Classical.byContradiction
        intro hbig
        have lower := Nat.mul_le_mul_right S (show 3 ≤ (z::cs).length by omega)
        omega
      have up := Nat.mul_le_mul_right W lim
      subst D
      omega
    · have up := Nat.mul_le_mul_right W cap
      have lo := Nat.mul_le_mul_left W (show 2 ≤ D by omega)
      omega

/-- In the exceptional all-zero tuple each of three charges is W/4.
The receiver has weight 4W and has already used at most 3/8 of it. -/
theorem transfer (W q used : Nat) (unitCost : 4*q = W)
    (spent : 8*used ≤ 3*(4*W)) :
    2*(q+q) ≤ W ∧ 2*(used+q) ≤ 4*W := by omega

#print axioms mixed_budget
#print axioms transfer
/-- One witness per charging endpoint. S is the total restored length,
D the actual central coefficient of the restored tuple. -/
def Realizes (S W D : Nat) (z : Charge) : Prop :=
  ∃ a b c r k u v w : Nat,
    a+b+c+r = 2*k ∧
    delta (ends r (triple a b c)) k < 0 ∧
    z.width = r+u+v+w-2 ∧ 0 < z.width ∧
    S = z.width+(a+u)+(b+v)+(c+w) ∧
    W = (z.width+2)*z.cost ∧
    delta (extend z.width (triple (a+u) (b+v) (c+w))) ((k+u+v+w-1:Nat):Int) = (D:Int)

theorem realized_budget (cs : List Charge) (S W D : Nat)
    (cap : cs.length ≤ 4) (sub : widths cs ≤ S)
    (actual : ∀ z ∈ cs, Realizes S W D z) :
    3*costs cs ≤ 2*(W*D) := by
  apply mixed_budget cs S W D cap sub
  intro z hz
  obtain ⟨a,b,c,r,k,u,v,w,deg,loss,eq,pos,total,wt,rest⟩ := actual z hz
  obtain ⟨_,_,_,gain,half⟩ := central_recovery a b c r k u v w deg loss
  rw [eq] at rest
  rw [rest] at gain
  refine ⟨by omega, pos, ?_, ?_⟩
  · rw [wt]
    exact Nat.mul_le_mul_right z.cost (by omega)
  · intro h
    have := half (by omega)
    omega

#print axioms realized_budget
end Central
