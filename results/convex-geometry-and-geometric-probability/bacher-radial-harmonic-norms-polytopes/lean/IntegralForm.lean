import BorelFunctions
open scoped BigOperators Real InnerProductSpace ENNReal NNReal Topology
open Set Function MeasureTheory Filter Bornology
namespace Bacher
noncomputable section

theorem bb_mul_integrable {m : ℕ} (f g : BB m) : Integrable (fun x=>f.1 x*g.1 x) (surface m) := by
  obtain ⟨C,hC,hf⟩ := bb_bound f
  obtain ⟨D,hD,hg⟩ := bb_bound g
  apply Integrable.of_bound ((bb_measurable f).mul (bb_measurable g)).aestronglyMeasurable (C*D)
  exact ae_of_all _ (fun x=>by change ‖f.1 x*g.1 x‖≤C*D; rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul (hf x) (hg x) (abs_nonneg _) hC)

def bbPair {m : ℕ} (f g : BB m) : ℝ := ∫x,f.1 x*g.1 x ∂surface m

theorem bbPair_add_left {m : ℕ} (f g h : BB m) : bbPair (f+g) h=bbPair f h+bbPair g h := by
  unfold bbPair
  change (∫x,(f.1 x+g.1 x)*h.1 x ∂surface m)=_
  simp_rw [add_mul]
  exact integral_add (bb_mul_integrable f h) (bb_mul_integrable g h)
theorem bbPair_add_right {m : ℕ} (f g h : BB m) : bbPair f (g+h)=bbPair f g+bbPair f h := by
  unfold bbPair
  change (∫x,f.1 x*(g.1 x+h.1 x) ∂surface m)=_
  simp_rw [mul_add]
  exact integral_add (bb_mul_integrable f g) (bb_mul_integrable f h)
theorem bbPair_smul_left {m : ℕ} (c : ℝ) (f g : BB m) : bbPair (c•f) g=c•bbPair f g := by
  unfold bbPair
  change (∫x,(c*f.1 x)*g.1 x ∂surface m)=c*(∫x,f.1 x*g.1 x ∂surface m)
  simp_rw [mul_assoc]; exact integral_const_mul _ _
theorem bbPair_smul_right {m : ℕ} (c : ℝ) (f g : BB m) : bbPair f (c•g)=c•bbPair f g := by
  unfold bbPair
  change (∫x,f.1 x*(c*g.1 x) ∂surface m)=c*(∫x,f.1 x*g.1 x ∂surface m)
  simp_rw [mul_left_comm]; exact integral_const_mul _ _

def integralForm (m : ℕ) : BB m→ₗ[ℝ]BB m→ₗ[ℝ]ℝ :=
  LinearMap.mk₂ ℝ bbPair bbPair_add_left bbPair_smul_left bbPair_add_right bbPair_smul_right

/-- Actual normalized-sphere L² product of bounded Borel functions is
rotation invariant, proved by the pushforward measure identity. -/
theorem bbPair_orthogonal {m : ℕ} (L : Space m≃ₗᵢ[ℝ]Space m) (f g : BB m) :
    bbPair (bbOrthogonal L f) (bbOrthogonal L g)=bbPair f g := by
  let R := sphRotate L.symm
  have hR := surface_rotate L.symm
  have hme : AEStronglyMeasurable (fun x=>f.1 x*g.1 x) ((surface m).map R) :=
    ((bb_measurable f).mul (bb_measurable g)).aestronglyMeasurable
  have H := integral_map (μ:=surface m) hR.measurable.aemeasurable hme
  have hr : (surface m).map R=surface m := hR.map_eq
  rw [hr] at H
  exact H.symm

theorem bbPair_nonneg {m : ℕ} (f : BB m) : 0≤bbPair f f :=
  integral_nonneg (fun x=>mul_self_nonneg (f.1 x))
end
end Bacher
