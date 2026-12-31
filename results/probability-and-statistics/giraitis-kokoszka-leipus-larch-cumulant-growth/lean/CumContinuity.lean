import Continuity
namespace Larch
noncomputable section
open scoped ENNReal NNReal BigOperators
open MeasureTheory Filter Topology
set_option maxHeartbeats 170000

lemma lp_reduce_cont {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℝ≥0∞}
    (hpq : p≤q) {X : ℕ→Ω→ℝ} {Z : Ω→ℝ} (hX : ∀ n,MemLp (X n) q μ)
    (hZ : MemLp Z q μ) (h : convergesLp μ q X Z) :
    convergesLp μ p X Z := by
  unfold convergesLp at h ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n=>zero_le)
    (fun n=>eLpNorm_le_eLpNorm_of_exponent_le hpq ((hX n).sub hZ).aestronglyMeasurable)

lemma holder4 : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_ofNat 2]
    rw [← ENNReal.coe_inv (by norm_num : (4:ℝ≥0)≠0), ← ENNReal.coe_inv (by norm_num : (2:ℝ≥0)≠0), ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num⟩
lemma holder2 : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_inv (by norm_num : (2:ℝ≥0)≠0), ← ENNReal.coe_add, inv_one, ← ENNReal.coe_one, ENNReal.coe_inj]
    norm_num⟩

theorem cumulant_continuity : CumulantContinuity := by
  intro μ hμ X Z hX hZ h
  letI : IsProbabilityMeasure μ := hμ
  letI : ENNReal.HolderTriple 4 4 2 := holder4
  letI : ENNReal.HolderTriple 2 2 1 := holder2
  let A (g : Groups) := lp_center_cont (p:=4) (by norm_num) (by norm_num)
    (fun n=>hX n g) (hZ g) (h g)
  let P (g k : Groups) := lp_mul_cont (p:=4) (q:=4) (r:=2)
    (by norm_num) (by norm_num) (by norm_num)
    (A g).1 (A k).1 (A g).2.1 (A k).2.1 (A g).2.2 (A k).2.2
  have HC (g k : Groups) : Tendsto (fun n=>cov μ (X n g) (X n k)) atTop (𝓝 (cov μ (Z g) (Z k))) := by
    unfold cov
    exact lp_integral_cont
      (fun n=>((P g k).1 n).mono_exponent (by norm_num))
      ((P g k).2.1.mono_exponent (by norm_num))
      (lp_reduce_cont (by norm_num) (P g k).1 (P g k).2.1 (P g k).2.2)
  have H := lp_mul_cont (p:=2) (q:=2) (r:=1) (by norm_num) (by norm_num) (by norm_num)
    (P 0 1).1 (P 2 3).1 (P 0 1).2.1 (P 2 3).2.1 (P 0 1).2.2 (P 2 3).2.2
  have HQ : Tendsto (fun n=>∫ x,∏ g : Groups,center μ (X n g) x ∂μ) atTop
      (𝓝 (∫ x,∏ g : Groups,center μ (Z g) x ∂μ)) := by
    have H' := lp_integral_cont H.1 H.2.1 H.2.2
    simpa [Groups,Fin.prod_univ_succ,mul_assoc] using H'
  unfold cum4
  exact ((HQ.sub ((HC 0 1).mul (HC 2 3))).sub ((HC 0 2).mul (HC 1 3))).sub ((HC 0 3).mul (HC 1 2))

end
end Larch
#print axioms Larch.cumulant_continuity
