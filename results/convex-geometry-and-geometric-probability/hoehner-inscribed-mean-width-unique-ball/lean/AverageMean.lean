import Haar
import Cells
namespace Hoehner
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {N : ℕ} [NeZero N]
variable (H : HaarData E)
local instance : IsProbabilityMeasure H.ρ := H.probR
local instance : IsProbabilityMeasure H.σ := H.probS

lemma score_rotate (R : Rot E) (x : Fin N → E) (u : U E) :
    score (fun i => R.symm (x i)) u = score x (rotateUnit R u) := by
  have he (i : Fin N) : ⟪R.symm (x i),(u:E)⟫_ℝ=⟪x i,R (u:E)⟫_ℝ := by
    rw [← R.inner_map_map (R.symm (x i)) (u:E)]
    simp
  apply le_antisymm
  · apply score_le
    intro i
    rw [he]
    exact score_ge x (R u) i
  · apply score_le
    intro i
    change ⟪x i,R (u:E)⟫_ℝ ≤ _
    rw [← he i]
    exact score_ge (fun j => R.symm (x j)) u i

lemma poly_rotate (R : Rot E) (x : Fin N → E) :
    polyMean H.σ (fun i => R.symm (x i)) = polyMean H.σ x := by
  have hi := integral_map (H.sphereInv R).measurable.aemeasurable
    (f := fun u : U E => score x u)
    (by rw [(H.sphereInv R).map_eq]; exact (score_int H.σ x).aestronglyMeasurable)
  rw [(H.sphereInv R).map_eq] at hi
  unfold polyMean
  calc
    (∫ u : U E, score (fun i => R.symm (x i)) u ∂H.σ) = ∫ u, score x (rotateUnit R u) ∂H.σ :=
      integral_congr_ae (ae_of_all _ (score_rotate R x))
    _ = ∫ u : U E, score x u ∂H.σ := hi.symm

def aVec (a : Fin N → U E) : Fin N → E := fun i => (a i:E)
def bVec (X : U E → E) (a : Fin N → U E) (R : Rot E) : Fin N → E := fun i => back X (a i) R

def L (a : Fin N → U E) (X : U E → E) (R : Rot E) : ℝ :=
  fixedMean H.σ (aVec a) (bVec X a R)

lemma L_integrable (a : Fin N → U E) {X : U E → E} (hX : Measurable X) {C : ℝ}
    (hb : ∀ u, ‖X u‖≤C) : Integrable (L H a X) H.ρ := by
  unfold L fixedMean bVec
  apply integrable_finset_sum
  intro i hi
  exact (back_integrable H hX hb (a i)).inner_const _

lemma L_mean (K : Body E) (X : Selector K) {C : ℝ} (hb : ∀ u, ‖X.x u‖≤C) (a : Fin N → U E) :
    (∫ R, L H a X.x R ∂H.ρ) = mean H.σ K * polyMean H.σ (aVec a) := by
  unfold L fixedMean bVec
  rw [integral_finset_sum]
  · simp_rw [← avg_inner H H.ρ X.meas hb,avg_support H K X hb,real_inner_smul_left,← Finset.mul_sum]
    rw [show (∑ i, ⟪(a i:E),moment H.σ (aVec a) i⟫_ℝ) = fixedMean H.σ (aVec a) (aVec a) by rfl, fixedMean_self]
  · intro i hi
    exact (back_integrable H X.meas hb (a i)).inner_const _

lemma L_bound (K : Body E) (X : Selector K) (a : Fin N → U E)
    (hmax : ∀ b : Fin N → E, b ∈ feasible K N → polyMean H.σ b ≤ optimum H.σ K N)
    (R : Rot E) : L H a X.x R ≤ polyMean H.σ (bVec X.x a R) ∧
      polyMean H.σ (bVec X.x a R) ≤ optimum H.σ K N := by
  refine ⟨fixedMean_le H.σ _ _,?_⟩
  change polyMean H.σ (fun i => R.symm (X.x (rotateUnit R (a i)))) ≤ _
  rw [poly_rotate H R]
  exact hmax _ (fun i => X.mem (rotateUnit R (a i)))

lemma mean_bound (K : Body E) (X : Selector K) {C : ℝ} (hb : ∀ u, ‖X.x u‖≤C) (a : Fin N → U E)
    (hmax : ∀ b : Fin N → E, b ∈ feasible K N → polyMean H.σ b ≤ optimum H.σ K N) :
    mean H.σ K * polyMean H.σ (aVec a) ≤ optimum H.σ K N := by
  rw [← L_mean H K X hb a]
  have he := integral_mono (L_integrable H a X.meas hb) (integrable_const (optimum H.σ K N))
    (fun R => (L_bound H K X a hmax R).1.trans (L_bound H K X a hmax R).2)
  simpa using he

lemma equal_fixed (K : Body E) (X : Selector K) {C : ℝ} (hb : ∀ u, ‖X.x u‖≤C) (a : Fin N → U E)
    (hmax : ∀ b : Fin N → E, b ∈ feasible K N → polyMean H.σ b ≤ optimum H.σ K N)
    (he : mean H.σ K * polyMean H.σ (aVec a) = optimum H.σ K N) :
    ∀ᵐ R ∂H.ρ, fixedMean H.σ (aVec a) (bVec X.x a R)=polyMean H.σ (bVec X.x a R) := by
  have hi : ∫ R, L H a X.x R ∂H.ρ = ∫ R : Rot E, optimum H.σ K N ∂H.ρ := by
    rw [L_mean H K X hb a,he]
    simp
  have h := (integral_eq_iff_of_ae_le (L_integrable H a X.meas hb) (integrable_const (optimum H.σ K N))
    (ae_of_all _ fun R => (L_bound H K X a hmax R).1.trans (L_bound H K X a hmax R).2)).mp hi
  filter_upwards [h] with R hR
  have hb' := L_bound H K X a hmax R
  change L H a X.x R = polyMean H.σ (bVec X.x a R)
  linarith [hb'.1,hb'.2]

end
end Hoehner
