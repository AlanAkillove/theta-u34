import Route
import Layers
namespace Paired.Band
open Central

/-- The local degree is measured after each side pays one rank unit.
A missing endpoint in the low row instead contributes one more unit,
balanced by the change in global rank. -/
def degree : Packet → Nat
  | .low n => n
  | .high n => n+1
  | .inner r => 2*(r.base+1)+r.width

def address (p : Cells) : Profile :=
  (degree p.1, degree p.2.1, degree p.2.2.1, degree p.2.2.2)

def subtotal (xs : List Cells) (r : Profile) (f : Cells → Int) :=
  ((xs.filter fun p => address p == r).map f).sum

def unique : List Profile → List Profile
  | [] => []
  | p::ps => if p ∈ ps then unique ps else p :: unique ps

theorem member (xs : List Profile) (p : Profile) : p ∈ unique xs ↔ p ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons q qs ih =>
    rw [unique]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem unique_nd (xs : List Profile) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons q qs ih =>
    rw [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by rw [member]; assumption, ih⟩

def addresses (xs : List Cells) := unique (xs.map address)

theorem hits (xs : List Profile) (p : Profile) (nd : xs.Nodup) (hp : p ∈ xs) (v : Int) :
    (xs.map fun q => if p = q then v else 0).sum = v := by
  induction xs with
  | nil => contradiction
  | cons q xs ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    by_cases e : p=q
    · subst p
      have zero : (xs.map fun r => if q=r then v else (0:Int)).sum = 0 := by
        have z : (xs.map fun r => if q=r then v else (0:Int)) = xs.map (fun _ => (0:Int)) := by
          apply List.map_congr_left
          intro r hr
          simp [show q ≠ r from fun h => n (h ▸ hr)]
        rw [z]
        clear ih nd n hp z
        induction xs <;> simp_all
      rw [List.map_cons, List.sum_cons, zero]
      simp
    · rw [List.map_cons, List.sum_cons, ih nd (by simpa [e] using hp)]
      simp [e]

theorem sub_eq (xs : List Cells) (r : Profile) (f : Cells → Int) :
    subtotal xs r f = (xs.map fun p => if address p = r then f p else 0).sum := by
  unfold subtotal
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : address p = r <;> simp [h, ih]

theorem partition_rows (xs : List Cells) (f : Cells → Int) :
    ((addresses xs).map fun r => subtotal xs r f).sum = (xs.map f).sum := by
  simp only [sub_eq]
  rw [swap_sum]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact hits (addresses xs) (address p) (unique_nd _) (by rw [addresses,member]; exact List.mem_map.mpr ⟨p,hp,rfl⟩) _

def row (xs : List Cells) (k : Nat) (r : Profile) : Layer :=
  ⟨subtotal xs r (assigned .inside k), subtotal xs r (assigned .mixed k),
    subtotal xs r (assigned .boundary k)⟩

def layers (a b c d k : Nat) : List Layer :=
  let xs := grid a b c d
  (addresses xs).map (row xs k)

theorem recover_rows (a b c d k : Nat) :
    let ls := layers a b c d k
    let t : Profile := (a+2,b+2,c+2,d+2)
    12 * phaseGap .inside t (k+1) = (ls.map Layer.inside).sum ∧
    12 * phaseGap .mixed t (k+1) = (ls.map Layer.mixed).sum ∧
    12 * phaseGap .boundary t (k+1) = (ls.map Layer.boundary).sum := by
  simp only [layers, List.map_map, Function.comp_def, row, partition_rows, route_eq, and_self]

#print axioms recover_rows

end Paired.Band
