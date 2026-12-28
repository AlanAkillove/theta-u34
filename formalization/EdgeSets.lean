import Duality
namespace Paired.Band
namespace Theta

def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bits n).map (true :: ·) ++ (bits n).map (false :: ·)

def paths : Nat → List Path
  | 0 => []
  | n+1 => (bits n).map (Prod.mk true) ++ (bits n).map (Prod.mk false)

def masks : List Nat → List Graph
  | [] => [[]]
  | n::ns => (paths n).flatMap fun p => (masks ns).map (p :: ·)

theorem mem_bits (n : Nat) (xs : List Bool) : xs ∈ bits n ↔ xs.length=n := by
  induction n generalizing xs with
  | zero => simp [bits]
  | succ n ih =>
    cases xs with
    | nil => simp [bits]
    | cons b bs => cases b <;> simp [bits,ih]

theorem mem_paths (n : Nat) (p : Path) : p ∈ paths n ↔ len p=n := by
  obtain ⟨b,bs⟩ := p
  cases n <;> cases b <;> simp [paths,len,mem_bits]

theorem mem_masks (ns : List Nat) (F : Graph) : F ∈ masks ns ↔ F.map len=ns := by
  induction ns generalizing F with
  | nil => simp [masks]
  | cons n ns ih =>
    cases F <;> simp [masks,mem_paths,ih]

theorem bits_nd (n : Nat) : (bits n).Nodup := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,List.nodup_append]
    simp [List.Nodup,List.pairwise_map,Ne] at ih ⊢
    grind

theorem paths_nd (n : Nat) : (paths n).Nodup := by
  cases n with
  | zero => simp [paths]
  | succ n =>
    have h := bits_nd n
    rw [paths,List.nodup_append]
    simp [List.Nodup,List.pairwise_map,Ne] at h ⊢
    grind

theorem masks_nd (ns : List Nat) : (masks ns).Nodup := by
  induction ns with
  | nil => simp [masks]
  | cons n ns ih =>
    rw [masks]
    have nd := paths_nd n
    generalize paths n = xs at nd ⊢
    induction xs with
    | nil => simp
    | cons p ps step =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,step b,?_⟩
      · simpa [List.Nodup,List.pairwise_map,Ne] using ih
      · intro x hx y hy eq
        obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨q,hq,w⟩ := List.mem_flatMap.mp hy
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp w
        exact a ((List.cons.inj eq).1.symm ▸ hq)

theorem bits_total (n : Nat) (f : Nat → Nat) :
    Paired.total (bits n) (fun xs => f (gaps xs)) = bin n f := by
  induction n generalizing f with
  | zero => simp [bits,gaps,bin,Paired.total,choose]
  | succ n ih =>
    rw [bits,bin_succ,← ih,← ih]
    simp [Function.comp_def,Paired.total,gaps,Nat.add_comm]

theorem paths_total (n : Nat) (f : Nat → Nat) :
    Paired.total (paths (n+1)) (fun p => f (missing p)) = bin (n+1) f := by
  rw [paths,bin_succ,← bits_total,← bits_total]
  simp [Function.comp_def,Paired.total,missing,gaps,Nat.add_comm]

theorem masks_total (n : Nat) (ns : List Nat) (f : List Nat → Nat) :
    Paired.total (masks ((n+1)::ns)) (fun F => f (holes F)) =
    bin (n+1) (fun k => Paired.total (masks ns) (fun G => f (k::holes G))) := by
  rw [masks,← paths_total]
  induction paths (n+1) with
  | nil => rfl
  | cons p ps ih =>
    unfold Paired.total at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    simp [Function.comp_def,holes]
end Theta
end Paired.Band
