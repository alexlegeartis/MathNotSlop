import Endpoint
namespace Pietsch
noncomputable section
universe u

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- From IV-0658's suggested elementary domination: no normalization of
the sequence, so zero operators and q=r cause no exception. -/
lemma upgrade_exponent {h : ℕ → ℝ} {q r : ℝ} (h0 : ∀ i, 0 ≤ h i)
    (hd : Antitone h) (hq : 0 ≤ q) (hqr : q ≤ r)
    (hs : Summable (fun i => (h i)^q)) : Summable (fun i => (h i)^r) := by
  apply Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (h0 i) _)
    _ (hs.mul_right ((h 0)^(r-q)))
  intro i
  calc
    (h i)^r = (h i)^q * (h i)^(r-q) := by
      rw [← Real.rpow_add_of_nonneg (h0 i) hq (sub_nonneg.mpr hqr), add_comm q, sub_add_cancel]
    _ ≤ (h i)^q * (h 0)^(r-q) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (h0 i) (hd (Nat.zero_le i)) (sub_nonneg.mpr hqr))
        (Real.rpow_nonneg (h0 i) q)

lemma q_le_endpoint {p q:ℝ}(hp:0<p)(hq:0<q)(H:1/p+1≤1/q):q≤qEndpoint p:=by
  have P:0<qEndpoint p:=qEndpoint_pos hp
  have E:(1:ℝ)/qEndpoint p=1/p+1:=by
    simp only [one_div,qEndpoint_inv hp,add_comm]
  rw [←E] at H
  simpa using (div_le_div_iff₀ P hq).mp H

/-- Exact question A. Both positive quasi-Banach exponents are
arbitrary, including p,q<1 and the boundary equality. -/
theorem pietsch_question_A (S:X→L[𝕜] Y)(prior:UllrichBound S)
    {p q:ℝ}(hp:0<p)(hq:0<q)(H:1/p+1≤1/q)
    (membership:HilbIdeal S q) : AppIdeal S p := by
  have M:HilbIdeal S (qEndpoint p):=upgrade_exponent (hilb_nonneg S)
    (hilb_antitone S) hq.le (q_le_endpoint hp hq H) membership
  exact (endpoint_power S prior hp M).1

lemma endpoint_norm_identity (p D:ℝ)(hp:0<p)(hD:0≤D):
    ((Real.exp 1)^p*D^(p+1))^(p⁻¹)=Real.exp 1*D^((qEndpoint p)⁻¹):=by
  rw [Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.rpow_nonneg hD _),
      ←Real.rpow_mul (Real.exp_pos _).le,←Real.rpow_mul hD,
      mul_inv_cancel₀ hp.ne',Real.rpow_one,qEndpoint_inv hp]
  congr 2
  field_simp [hp.ne']

/-- Stronger endpoint quasi-norm estimate e, as opposed to the older
Carleman-based factor e^(1+1/p). -/
theorem endpoint_quasiNorm (S:X→L[𝕜] Y)(prior:UllrichBound S){p:ℝ}(hp:0<p)
    (H:HilbIdeal S (qEndpoint p)):
    quasiNorm (app S) p≤Real.exp 1*quasiNorm (hilb S) (qEndpoint p):=by
  have E:=endpoint_power S prior hp H
  have D:=powerSum_nonneg (hilb_nonneg S) (qEndpoint p)
  unfold quasiNorm
  calc
    _≤((Real.exp 1)^p*(powerSum (hilb S) (qEndpoint p))^(p+1))^(p⁻¹):=
      Real.rpow_le_rpow (powerSum_nonneg (app_nonneg S) p) E.2 (inv_nonneg.mpr hp.le)
    _=_:=endpoint_norm_identity p _ hp D

/-- The precise constant printed in the pinned note is a corollary
of the stronger estimate. -/
theorem pinned_endpoint_quasiNorm (S:X→L[𝕜] Y)(prior:UllrichBound S){p:ℝ}(hp:0<p)
    (H:HilbIdeal S (qEndpoint p)):
    quasiNorm (app S) p≤Real.exp (1+1/p)*quasiNorm (hilb S) (qEndpoint p):=by
  refine (endpoint_quasiNorm S prior hp H).trans ?_
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [one_div_pos.mpr hp])) 
  exact Real.rpow_nonneg (powerSum_nonneg (hilb_nonneg S) _) _

theorem pinned_endpoint_power (S:X→L[𝕜] Y)(prior:UllrichBound S){p:ℝ}(hp:0<p)
    (H:HilbIdeal S (qEndpoint p)):
    powerSum (app S) p≤Real.exp (p+1)*(powerSum (hilb S) (qEndpoint p))^(p+1):=by
  refine (endpoint_power S prior hp H).2.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (powerSum_nonneg (hilb_nonneg S) _) _)
  rw [Real.exp_one_rpow]
  exact Real.exp_le_exp.mpr (by linarith)

end
end Pietsch
