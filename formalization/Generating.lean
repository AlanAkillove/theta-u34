import Factors
namespace Paired

def partialCount (a b c d k : Nat) :=
  bin a fun u => bin b fun v => bin c fun w => bin d fun z =>
    proper [u,v,w,z] k

/-- The excluded product counts a genuine subfamily, so subtraction is exact. -/
theorem partition_product (a b c d k : Nat) :
    product4 noSingle a b c d k =
      partialCount a b c d k + product4 thick a b c d k := by
  rw [product_count, product_count]
  simp only [partition_P, bin_add, partialCount]

theorem partition_count (a b c d k : Nat) :
    hNat (a,b,c,d) k =
      partialCount a b c d k + shift (product4 occupied a b c d) k := by
  have part (u v w z : Nat) := partition_H [u,v,w,z] rfl k
  simp only [hNat, part, bin_add, partialCount]
  cases k <;> simp only [shift, bin_empty, product_count]

/-- Four-path generating function, coefficient by coefficient. -/
theorem generating (a b c d k : Nat) :
    hNat (a,b,c,d) k =
      product4 noSingle a b c d k - product4 thick a b c d k +
        shift (product4 occupied a b c d) k := by
  rw [partition_product, Nat.add_sub_cancel, partition_count]

def fCoeffM (m r : Nat) := if 2 ≤ r then choose m r else 0
def PcoeffM (m d : Nat) := if d = 0 then 1 else fCoeffM m (d+1)
def QcoeffM (m d : Nat) := choose m (d+1)
def FcoeffM (m d : Nat) := fCoeffM m (d+1)

def hCoeff (a b c d k : Nat) :=
  let termP := conv4 (PcoeffM a) (PcoeffM b) (PcoeffM c) (PcoeffM d) k
  let termF := conv4 (FcoeffM a) (FcoeffM b) (FcoeffM c) (FcoeffM d) k
  let termQ := if k = 0 then 0 else
    conv4 (QcoeffM a) (QcoeffM b) (QcoeffM c) (QcoeffM d) (k-1)
  termP - termF + termQ

theorem hNat_eq_hCoeff (a b c d k : Nat) : hNat (a,b,c,d) k = hCoeff a b c d k := by
  have p (n : Nat) : localSeries noSingle n = PcoeffM n := by
    funext i
    rw [free_factor, thick_factor]
    rfl
  have f (n : Nat) : localSeries thick n = FcoeffM n := funext (thick_factor n)
  have q (n : Nat) : localSeries occupied n = QcoeffM n := funext (positive_factor n)
  rw [generating]
  simp only [product4, p, f, q, hCoeff]
  cases k <;> rfl

theorem convolution_gap (a b c d k : Nat) :
    (hCoeff a b c d (k+1) : Int) * hCoeff a b c d (k+1) -
      (hCoeff a b c d k : Int) * hCoeff a b c d (k+2) =
    weighted (a,b,c,d) (profiles (a,b,c,d)) (fun t => localGap t (k+1)) := by
  simp only [← hNat_eq_hCoeff]
  exact gap_identity (a,b,c,d) k

#print axioms partition_product
#print axioms generating
#print axioms hNat_eq_hCoeff
#print axioms convolution_gap
end Paired
