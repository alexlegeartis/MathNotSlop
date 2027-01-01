import Reciprocal
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Bilinear
open Filter Topology Set
namespace Helson
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
structure ShiftModel (E : Set ℂ) where
  J : Y →L[ℂ] C0
  inj : Function.Injective J
  S : ℤ → Y ≃ₗᵢ[ℂ] Y
  zero : ∀ y, S 0 y=y
  add : ∀ n m y, S n (S m y)=S (n+m) y
  equivariant : ∀ n y, J (S n y)=shift n (J y)
  supported : ∀ y, J y ∈ suppSpace E
variable {E : Set ℂ} (M : ShiftModel (Y:=Y) E)
lemma shift_opNorm (n : ℤ) : ‖(M.S n).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
  (M.S n).toLinearIsometry.toContinuousLinearMap.opNorm_le_bound zero_le_one fun y => by simp
lemma calc_summable (a : Wiener) : Summable (fun n => a.val n • (M.S n).toLinearIsometry.toContinuousLinearMap) := by
  refine Summable.of_norm_bounded (f:=fun n : ℤ=>a.val n • (M.S n).toLinearIsometry.toContinuousLinearMap) (g:=fun n=>‖a.val n‖) a.property ?_
  intro n
  calc
    ‖a.val n • (M.S n).toLinearIsometry.toContinuousLinearMap‖ ≤ ‖a.val n‖*‖(M.S n).toLinearIsometry.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ ‖a.val n‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (shift_opNorm M n) (norm_nonneg (a.val n))
def run (a : Wiener) : Y →L[ℂ] Y := ∑' n : ℤ, a.val n • (M.S n).toLinearIsometry.toContinuousLinearMap
lemma run_coord (a : Wiener) (y : Y) (k : ℤ) : M.J (run M a y) k = pair a (shift k (M.J y)) := by
  rw [pair_apply]
  unfold run
  let evalOp : (Y →L[ℂ] Y) →L[ℂ] ℂ := (coord k).comp (M.J.comp (ContinuousLinearMap.apply ℂ Y y))
  change evalOp (∑' n : ℤ, a.val n • (M.S n).toLinearIsometry.toContinuousLinearMap)=_
  rw [ContinuousLinearMap.map_tsum _ (calc_summable M a)]
  apply tsum_congr
  intro n
  change (M.J (a.val n • M.S n y)) k = a.val n*(M.J y) (n+k)
  rw [map_smul,M.equivariant]
  change a.val n*(M.J y) (k+n) = _
  rw [add_comm]
lemma run_comm (a : Wiener) (y : Y) : M.S 1 (run M a y) = run M a (M.S 1 y) := by
  apply M.inj
  ext k
  rw [M.equivariant,shift_apply,run_coord,run_coord,M.equivariant,shift_comp]
lemma run_resolve (a : Wiener) (lam : ℂ)
    (ha : vanishesNear E (subW (subW (scaleW lam a) (translate 1 a)) (delta 0))) (y : Y) :
    lam • run M a y - M.S 1 (run M a y)=y := by
  apply M.inj
  ext k
  rw [map_sub,map_smul,M.equivariant]
  change lam*(M.J (run M a y)) k-(M.J (run M a y)) (k+1) = (M.J y) k
  rw [run_coord,run_coord]
  have h := reciprocal_pair a (shift_support k (M.supported y)) ha
  rw [shift_comp,add_comm 1 k,shift_apply,zero_add] at h
  exact h
lemma spectrum_sub (H : LocalReciprocal) (hE : IsCompact E) (hCircle : E⊆unitCircle) :
    spectrum ℂ (M.S 1).toLinearIsometry.toContinuousLinearMap ⊆ E := by
  intro lam hlam
  by_contra hn
  obtain ⟨a,O,hO,hOE,ha⟩ := H E hE hCircle lam hn
  have hnear := reciprocal_near a hO hOE ha
  have hleft : (algebraMap ℂ (Y →L[ℂ] Y) lam - (M.S 1).toLinearIsometry.toContinuousLinearMap) * run M a=1 := by
    ext y
    exact run_resolve M a lam hnear y
  have hright : run M a * (algebraMap ℂ (Y →L[ℂ] Y) lam - (M.S 1).toLinearIsometry.toContinuousLinearMap)=1 := by
    ext y
    change run M a (lam • y - M.S 1 y)=y
    rw [map_sub,map_smul,← run_comm M]
    exact run_resolve M a lam hnear y
  rw [spectrum.mem_iff] at hlam
  exact hlam ⟨⟨_,_,hleft,hright⟩,rfl⟩
end
end Helson
