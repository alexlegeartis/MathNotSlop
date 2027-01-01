import Core
import Series
import Mathlib.Analysis.Complex.Basic
namespace HardyPower
open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
/-- Pointwise sum with canonical value zero when not summable; the series
lemma proves absolute convergence almost everywhere. -/
def mix (c:ℕ→ℝ) (K:ℕ→ℝ→ℂ) : ℝ→ℂ := fun x=>∑' j:ℕ,(c j:ℂ)*K j x
variable {μ:Measure ℝ} {c:ℕ→ℝ} {K:ℕ→ℝ→ℂ} {B:ℝ}
lemma weighted_integrable (hi:∀ j,Integrable (K j) μ) (j:ℕ) :
    Integrable (fun x=>(c j:ℂ)*K j x) μ := (hi j).const_mul _
lemma weighted_norm_integrals (hc:∀ j,0≤c j) (hs:Summable c) (hb:∀ j,L1norm μ (K j)≤B) :
    Summable (fun j:ℕ=>∫ x, ‖(c j:ℂ)*K j x‖ ∂μ) := by
  apply (hs.mul_right B).of_nonneg_of_le (fun j=>integral_nonneg (fun _=>norm_nonneg _))
  intro j
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc j)]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb j) (hc j)
lemma mix_integrable (hi:∀ j,Integrable (K j) μ) (hc:∀ j,0≤c j) (hs:Summable c)
    (hb:∀ j,L1norm μ (K j)≤B) : Integrable (mix c K) μ :=
  (HardySupport.series (weighted_integrable hi) (weighted_norm_integrals hc hs hb)).1
lemma mix_FT_hasSum (hi:∀ j,Integrable (K j) μ) (hc:∀ j,0≤c j) (hs:Summable c)
    (hb:∀ j,L1norm μ (K j)≤B) (ξ:ℝ) :
    HasSum (fun j:ℕ=>(c j:ℂ)*FT μ (K j) ξ) (FT μ (mix c K) ξ) := by
  let F (j:ℕ) (x:ℝ) := (c j:ℂ)*K j x
  let P (j:ℕ) (x:ℝ) := F j x*phase (-ξ) x
  have H := HardySupport.series (weighted_integrable hi) (weighted_norm_integrals hc hs hb)
  have he (j:ℕ) : (∫ x, ‖P j x‖ ∂μ) = ∫ x, ‖F j x‖ ∂μ := by simp [P,norm_mul,phase_norm]
  have L := HardySupport.series (F:=P) (fun j=>phase_mul_int (weighted_integrable hi j) (-ξ))
    ((weighted_norm_integrals hc hs hb).congr (fun j=>(he j).symm))
  have C : (∫ x, ∑' j,P j x ∂μ)=FT μ (mix c K) ξ := by
    unfold FT mix
    apply integral_congr_ae
    filter_upwards [H.2.1] with x hx
    change (∑' j,F j x*phase (-ξ) x)=(∑' j,F j x)*phase (-ξ) x
    exact hx.of_norm.tsum_mul_right _
  rw [←C]
  have E (j:ℕ) : (∫ x,P j x ∂μ)=(c j:ℂ)*FT μ (K j) ξ := by
    unfold P F FT
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  simpa only [E] using L.2.2

lemma mix_FT_zero (hi:∀ j,Integrable (K j) μ) (hc:∀ j,0≤c j) (hs:Summable c)
    (hb:∀ j,L1norm μ (K j)≤B) (ξ:ℝ) (hz:∀ j,FT μ (K j) ξ=0) :
    FT μ (mix c K) ξ=0 := by
  have H := mix_FT_hasSum hi hc hs hb ξ
  simp_rw [hz,mul_zero] at H
  exact H.unique hasSum_zero

lemma mix_FT_ge (hi:∀ j,Integrable (K j) μ) (hc:∀ j,0≤c j) (hs:Summable c)
    (hb:∀ j,L1norm μ (K j)≤B) (ξ:ℝ) (hp:∀ j,0≤(FT μ (K j) ξ).re) (j:ℕ) :
    c j*(FT μ (K j) ξ).re≤‖FT μ (mix c K) ξ‖ := by
  have H := Complex.hasSum_re (mix_FT_hasSum hi hc hs hb ξ)
  have E (i:ℕ) : ((c i:ℂ)*FT μ (K i) ξ).re=c i*(FT μ (K i) ξ).re := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [E] at H
  have G := H.summable.le_tsum j (fun i _=>mul_nonneg (hc i) (hp i))
  rw [H.tsum_eq] at G
  exact G.trans (Complex.re_le_norm _)
end
end HardyPower
