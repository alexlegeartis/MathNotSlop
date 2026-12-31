import Homometry
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
open scoped BigOperators
open Set Function
namespace Bacher
noncomputable section

/-- Integer two-deck equality tested against any function of the exact
ordered difference, not requiring a Fourier character or finite roots. -/
theorem pair_kernel_sum {k : ℕ} (b c : Mask k) (f : ℤ→ℝ) :
    ∑ p : FullWord k×FullWord k,f ((fcode b p.1:ℤ)-(fcode b p.2:ℤ))=
      ∑ p : FullWord k×FullWord k,f ((fcode c p.1:ℤ)-(fcode c p.2:ℤ)) := by
  apply Fintype.sum_equiv (fullPairEquiv b c)
  intro p
  exact congrArg f (fullPair_diff b c p)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def shiftedSum {k : ℕ} (U : ℤ→V→ₗ[ℝ] V) (b : Mask k) (v g : V) : V :=
  v+∑p : FullWord k,U (fcode b p) g

/-- The two-deck transfer for any invariant bilinear form. In particular
it applies to the L² inner product after a rotation-invariant spherical
harmonic projection, and to cross-products of different transforms. -/
theorem shiftedSum_bilinear {k : ℕ} (U : ℤ→V→ₗ[ℝ] V) (B : V→ₗ[ℝ] V→ₗ[ℝ] ℝ)
    (hzero : ∀v,U 0 v=v) (hadd : ∀i j v,U i (U j v)=U (i+j) v)
    (hinv : ∀i x y,B (U i x) (U i y)=B x y)
    (b c : Mask k) (v w g h : V) (hv : ∀i,U i v=v) (hw : ∀i,U i w=w) :
    B (shiftedSum U b v g) (shiftedSum U b w h)=B (shiftedSum U c v g) (shiftedSum U c w h) := by
  have hleft (i : ℤ) : B (U i g) w=B g w := by calc
    _ = B (U i g) (U i w) := by rw [hw]
    _ = _ := hinv i g w
  have hright (j : ℤ) : B v (U j h)=B v h := by calc
    _ = B (U j v) (U j h) := by rw [hv]
    _ = _ := hinv j v h
  have hp (i j : ℤ) : B (U i g) (U j h)=B g (U (j-i) h) := by
    rw [← hinv (-i) (U i g) (U j h),hadd,hadd,neg_add_cancel,hzero,show -i+j=j-i by ring]
  have he (m : Mask k) : B (shiftedSum U m v g) (shiftedSum U m w h)=
      B v w+(Fintype.card (FullWord k):ℝ)*B v h+
      (Fintype.card (FullWord k):ℝ)*B g w+
      ∑p : FullWord k×FullWord k,B g (U ((fcode m p.1:ℤ)-(fcode m p.2:ℤ)) h) := by
    unfold shiftedSum
    simp only [map_add,LinearMap.add_apply,map_sum,LinearMap.sum_apply]
    simp_rw [hleft,hright,hp]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have Hsum := Fintype.sum_prod_type (fun p : FullWord k×FullWord k=>B g (U ((fcode m p.1:ℤ)-(fcode m p.2:ℤ)) h))
    rw [Hsum]
    ring
  rw [he b,he c,pair_kernel_sum b c (fun i=>B g (U i h))]
end
end Bacher
