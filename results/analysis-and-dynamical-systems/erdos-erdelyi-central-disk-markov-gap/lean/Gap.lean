import Compare
import Truncation

noncomputable section
open Complex Real Polynomial Set Metric
namespace ErdosGap

def intervalNorm (p:Polynomial ℝ) : ℝ := sSup ((fun x:ℝ => |p.eval x|) '' Icc (-1) 1)

lemma norm_isBound (p:Polynomial ℝ) : Bound p (intervalNorm p) := by
  have hc : IsCompact ((fun x:ℝ => |p.eval x|) '' Icc (-1) 1) := isCompact_Icc.image (p.differentiable.continuous.abs)
  intro x hx
  exact le_csSup hc.bddAbove ⟨x,hx,rfl⟩

lemma norm_le {p:Polynomial ℝ} {M:ℝ} (hb:Bound p M) : intervalNorm p ≤ M := by
  apply csSup_le
  · exact ⟨|p.eval 0|,⟨0,by norm_num,rfl⟩⟩
  · rintro y ⟨x,hx,rfl⟩
    exact hb x hx

lemma norm_nonneg (p:Polynomial ℝ) : 0 ≤ intervalNorm p :=
  (abs_nonneg _).trans (norm_isBound p 0 (by norm_num))

lemma bound_pos {p:Polynomial ℝ} {M r:ℝ} (hr:0<r) (ha:Avoids p r) (hb:Bound p M) : 0<M := by
  have hn := ha 0 (by simpa using hr)
  have he : p.eval (0:ℝ)≠0 := by
    intro h
    have H := pc_eval_real p 0
    simp [h] at H
    exact hn H
  exact (abs_pos.mpr he).trans_le (hb 0 (by norm_num))

/-- The uniform limiting coefficient bound, expressed without any division by
possibly vanishing norms: for every positive tolerance, one degree threshold
works for all real polynomials satisfying the exact central-disk restriction. -/
theorem asymptotic_bound (growth : GrowthInput) (poisson : PoissonInput)
    (compare : LogCompareInput) (markov : MarkovInput) (cheb : ChebApproxInput)
    (r:ℝ) (hr:0<r) (hr1:r<1) (ε:ℝ) (he:0<ε) :
    ∃ N:ℕ, ∀ n:ℕ, N≤n → ∀ p:Polynomial ℝ, p.natDegree≤n → Avoids p r →
      intervalNorm p.derivative ≤ ((1-delta r)^2+ε)*(n:ℝ)^2*intervalNorm p := by
  have hη : 0<eta r/4 := by unfold eta; positivity
  have hd := delta_range hr hr1
  obtain ⟨N,hN⟩ := truncation markov cheb hd.1 hd.2.le hη ε he
  refine ⟨max N 1,?_⟩
  intro n hn p hp ha
  have hnN : N≤n := (le_max_left _ _).trans hn
  have hn1 : 0<n := (le_max_right N 1).trans hn
  have hb := norm_isBound p
  have hM := bound_pos hr ha hb
  have hs := strip_bound growth poisson compare hn1 hM hr hr1 hp hb ha
  exact norm_le (hN n hnN p (intervalNorm p) hM.le hp hb hs)

/-- Literal Erdős conjecture as posed in Erdélyi (1990), §9, p. 334.
The constant depends only on the radius and is strictly below one. -/
theorem erdos_conjecture (growth : GrowthInput) (poisson : PoissonInput)
    (compare : LogCompareInput) (markov : MarkovInput) (cheb : ChebApproxInput)
    (r:ℝ) (hr:0<r) (hr1:r<1) :
    ∃ c:ℝ, c<1 ∧ ∃ N:ℕ, ∀ n:ℕ, N≤n → ∀ p:Polynomial ℝ,
      p.natDegree≤n → Avoids p r → intervalNorm p.derivative≤c*(n:ℝ)^2*intervalNorm p := by
  have hd := delta_range hr hr1
  have hgap : (1-delta r)^2<1 := by
    nlinarith [mul_pos hd.1 (sub_pos.mpr hd.2)]
  let ε := (1-(1-delta r)^2)/2
  have he : 0<ε := by dsimp [ε]; linarith
  obtain ⟨N,hN⟩ := asymptotic_bound growth poisson compare markov cheb r hr hr1 ε he
  refine ⟨(1+(1-delta r)^2)/2,by linarith,N,?_⟩
  intro n hn p hp ha
  have hh := hN n hn p hp ha
  dsimp [ε] at hh
  convert hh using 1 <;> ring
end ErdosGap
