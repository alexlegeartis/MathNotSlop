import Weak
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section
variable {α:Type} [MeasurableSpace α]

def MultBound (r q:ℝ) (μ:Measure α) (b:α→ℝ≥0) (K:ℝ≥0) : Prop :=
  ∀ f:α→ℝ≥0, Measurable f → ∀ H:ℝ≥0,0<H → Bound r μ f H → Bound (r+q) μ (mulF b f) (K*H)

/-- The classical norm of pointwise multiplication L^r→L^p on a sigma-finite space
in the Banach range. See Maligranda–Persson (1989), Proposition 3 (and Theorem 3
for the equal-exponent case). The reduction to quasi-Banach exponents is below. -/
def BanachMultiplierPrior : Prop := ∀ {α:Type} [MeasurableSpace α] (μ:Measure α) [SigmaFinite μ]
    (r q:ℝ),0≤r → 0≤q → r+q≤1 → ∀ b:α→ℝ≥0, Measurable b → ∀ K:ℝ≥0,
      MultBound r q μ b K → Bound q μ b K

lemma mult_suff {μ:Measure α} {r q:ℝ} (hr:0≤r) (hq:0≤q) {b:α→ℝ≥0} (hb:Measurable b)
    {K:ℝ≥0} (hK:Bound q μ b K) : MultBound r q μ b K := by
  intro f hf H hH hB
  unfold Bound at *
  rw [add_comm]
  exact (L_mul hq hr hb hf).trans (by push_cast; gcongr)

lemma mult_necessity (mp:BanachMultiplierPrior) {μ:Measure α} [SigmaFinite μ] {r q:ℝ}
    (hr:0≤r) (hq:0≤q) {b:α→ℝ≥0} (hb:Measurable b) {K:ℝ≥0}
    (h:MultBound r q μ b K) : Bound q μ b K := by
  let a := 1/(1+r+q)
  have ha:0<a := by unfold a; positivity
  have hsum : a*r+a*q≤1 := by
    dsimp [a]
    field_simp [show 1+r+q≠0 by linarith]
    nlinarith
  have H : MultBound (a*r) (a*q) μ (powF b a) (K^a) := by
    intro f hf H0 hH0 hB
    let g:α→ℝ≥0 := powF f (1/a)
    have hg : Measurable g := measurable_powF hf (one_div_nonneg.mpr ha.le)
    have hgB : Bound r μ g (H0^(1/a)) := by
      unfold Bound g
      rw [L_pow hr (one_div_pos.mpr ha),show r/(1/a)=a*r by field_simp,ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr ha.le)]
      exact ENNReal.rpow_le_rpow hB (one_div_nonneg.mpr ha.le)
    have hBg := h g hg _ (NNReal.rpow_pos hH0) hgB
    have he : mulF (powF b a) f = powF (mulF b g) a := by
      funext x; simp only [mulF,powF,g,NNReal.mul_rpow,←NNReal.rpow_mul]
      rw [show (1/a)*a=1 by field_simp,NNReal.rpow_one]
    unfold Bound at *
    rw [he,L_pow (add_nonneg (mul_nonneg ha.le hr) (mul_nonneg ha.le hq)) ha,
      show (a*r+a*q)/a=r+q by field_simp]
    refine (ENNReal.rpow_le_rpow hBg ha.le).trans_eq ?_
    rw [←ENNReal.coe_rpow_of_nonneg _ ha.le,NNReal.mul_rpow,←NNReal.rpow_mul,show (1/a)*a=1 by field_simp,NNReal.rpow_one]
  have hfinal := mp μ (a*r) (a*q) (mul_nonneg ha.le hr) (mul_nonneg ha.le hq) hsum
    (powF b a) (measurable_powF hb ha.le) (K^a) H
  unfold Bound at hfinal ⊢
  rw [L_pow (mul_nonneg ha.le hq) ha,show a*q/a=q by field_simp,ENNReal.coe_rpow_of_nonneg _ ha.le] at hfinal
  exact (ENNReal.rpow_le_rpow_iff ha).1 hfinal

end
end Carlson
