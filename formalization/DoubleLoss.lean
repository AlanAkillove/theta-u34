import Adjacent
namespace Paired.Band.Theta.Many

/-- The same matroid violates two consecutive inequalities by any prescribed
factor. There are r+3 fast paths, one slower path and any nonempty fixed tail. -/
theorem adjacent (r M : Nat) (ms : List Nat) (fixed : 0<ms.length)
    (pos : ∀ m ∈ ms, 0<m) :
    ∃ K N : Nat, 0<K ∧ ∀ n : Nat, N≤n →
      let ns := List.replicate (r+3) (K*n) ++ n::ms
      let h := fun j => (flats ns j).length
      M*h (r+2)^2 < h (r+1)*h (r+3) ∧
      M*h (r+3)^2 < h (r+2)*h (r+4) := by
  let K := ratio r M ms
  let speeds := List.replicate (r+3) K ++ [1]
  have hk : 0<K := by unfold K ratio; omega
  have len : speeds.length=r+4 := by simp [speeds]
  have p : ∀ m ∈ speeds, 0<m := by
    intro m h
    simp [speeds] at h; omega
  obtain ⟨N,e⟩ := eventual speeds ms M (by omega) fixed pos p
  refine ⟨K,N+2,hk,?_⟩
  intro n hn
  refine ⟨first_loss r n M ms pos (by omega),?_⟩
  have h := e n (by omega)
  rw [len] at h
  simpa [scale,speeds] using h

/-- For s paths, every j from 2 through s-2 is attainable, even with
all fixed paths of length one. -/
theorem realize (s j M : Nat) (hj : 2≤j) (hs : j+2≤s) :
    ∃ ns : List Nat, ns.length=s ∧ (∀ x ∈ ns, 0<x) ∧
      M*(flats ns j).length^2 < (flats ns (j-1)).length*(flats ns (j+1)).length := by
  let speeds := List.replicate (j+1) 1
  let ms := List.replicate (s-(j+1)) 1
  have la : speeds.length=j+1 := by simp [speeds]
  have lb : ms.length=s-(j+1) := by simp [ms]
  have pa : ∀ a ∈ speeds, 0<a := by intro a h; simp [speeds] at h; omega
  have pb : ∀ a ∈ ms, 0<a := by intro a h; simp [ms] at h; omega
  obtain ⟨N,e⟩ := eventual speeds ms M (by omega) (by omega) pb pa
  refine ⟨scale speeds (N+1)++ms,?_,?_,?_⟩
  · simp only [List.length_append,scale,List.length_map,la,lb]; omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact Nat.mul_pos (pa _ hv) (by omega)
    · exact pb _ h
  · have h := e (N+1) (by omega)
    rw [la,show j+1-2=j-1 by omega] at h
    exact h

#print axioms adjacent
#print axioms realize
end Paired.Band.Theta.Many
