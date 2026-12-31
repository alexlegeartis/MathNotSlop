import Moments

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Pickands
variable {Ω:Type*} [MeasurableSpace Ω]

/-- Real Cauchy–Schwarz for the actual integral, derived directly from
nonnegativity of the integral of a squared linear combination. -/
theorem mean_mul_sq_le {μ:Measure Ω} {f g:Ω→ℝ} (hf:L2 μ f) (hg:L2 μ g):
    (mean μ (fun x=>f x*g x))^2≤mean μ (fun x=>f x^2)*mean μ (fun x=>g x^2):=by
  let A:=mean μ (fun x=>f x^2)
  let B:=mean μ (fun x=>g x^2)
  let C:=mean μ (fun x=>f x*g x)
  have hB:0≤B:=integral_nonneg (fun _=>sq_nonneg _)
  by_cases hB0:B=0
  · have hg0 : (fun x=>g x^2)=ᵐ[μ] 0:=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _=>sq_nonneg _)) hg.2).mp hB0
    have hg1 : (fun x=>f x*g x)=ᵐ[μ] 0:=by
      filter_upwards [hg0] with x hx
      change g x^2=0 at hx
      have hgx:g x=0:=by nlinarith
      simp [hgx]
    have hc:C=0:=by
      dsimp [C]
      rw [mean_congr hg1]
      simp [mean]
    change C^2≤A*B
    rw [hc,hB0]
    norm_num
  · have hBp:0<B:=lt_of_le_of_ne hB (Ne.symm hB0)
    let t:=C/B
    have hq:0≤mean μ (fun x=>(f x-t*g x)^2):=integral_nonneg (fun _=>sq_nonneg _)
    have he:(fun x:Ω=>(f x-t*g x)^2)=(fun x=>f x^2-(2*t)*(f x*g x)+t^2*g x^2):=by
      funext x; ring
    rw [he] at hq
    have hcL:=L2.mul_integrable hf hg
    rw [mean_add (f:=fun x=>f x^2-(2*t)*(f x*g x)) (g:=fun x=>t^2*g x^2)
      (hf.2.sub (hcL.const_mul _)) (hg.2.const_mul _),
      mean_sub hf.2 (hcL.const_mul _),mean_smul,mean_smul] at hq
    change 0≤A-(2*t)*C+t^2*B at hq
    have hh:=mul_nonneg hBp.le hq
    have ht:B*(A-(2*t)*C+t^2*B)=A*B-C^2:=by
      dsimp [t]
      field_simp [hB0] <;> ring
    rw [ht] at hh
    change C^2≤A*B
    linarith

lemma mean_sq_le {μ:Measure Ω} [IsProbabilityMeasure μ] {f:Ω→ℝ} (hf:L2 μ f):
    (mean μ f)^2≤mean μ (fun x=>f x^2):=by
  have h:=mean_mul_sq_le hf (L2.const μ (1:ℝ))
  have he:(fun x:Ω=>f x*1)=f:=by funext x; ring
  rw [he] at h
  simp only [one_pow,mean_const,mul_one] at h
  exact h

lemma tendsto_zero_sq_le {a d:ℝ→ℝ} (hd:Tendsto d atTop (𝓝 0))
    (ha:∀ᶠ t:ℝ in atTop,(a t)^2≤d t):Tendsto a atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he:=hd.eventually (gt_mem_nhds (pow_pos hε 2))
  filter_upwards [ha,he] with t ht hd'
  rw [Real.dist_eq,sub_zero]
  by_contra! hbad
  have hh:=pow_le_pow_left₀ hε.le hbad 2
  rw [sq_abs] at hh
  exact (not_lt_of_ge (hh.trans ht)) hd'

/-- General variance continuity is now itself proved, not passed in as
a new or estimator-specific assumption. -/
theorem verifiedVarianceContinuity : KnownVarianceContinuity := by
  intro Y inst μ instprob f g hg hf hmse
  let d : ℝ→ℝ:=fun a=>mean μ (fun x=>(f a x-g x)^2)
  let e : ℝ→ℝ:=fun a=>mean μ (fun x=>f a x-g x)
  let c : ℝ→ℝ:=fun a=>mean μ (fun x=>(f a x-g x)*g x)
  let G2:=mean μ (fun x=>g x^2)
  have hd:Tendsto d atTop (𝓝 0):=hmse
  have he : ∀ᶠ a:ℝ in atTop,(e a)^2≤d a:=by
    filter_upwards [hf] with a ha
    exact mean_sq_le (ha.sub hg)
  have hc : ∀ᶠ a:ℝ in atTop,(c a)^2≤d a*G2:=by
    filter_upwards [hf] with a ha
    exact mean_mul_sq_le (ha.sub hg) hg
  have htE:=tendsto_zero_sq_le hd he
  have hD2:Tendsto (fun a:ℝ=>d a*G2) atTop (𝓝 0):=by simpa using hd.mul_const G2
  have htC:=tendsto_zero_sq_le hD2 hc
  have hmem : ∀ᶠ a:ℝ in atTop, mean μ (f a)=mean μ g+e a:=by
    filter_upwards [hf] with a ha
    dsimp [e]
    rw [mean_sub ha.1 hg.1]
    ring
  have hmean:Tendsto (fun a:ℝ=>mean μ (f a)) atTop (𝓝 (mean μ g)):=by
    have hconst:Tendsto (fun _:ℝ=>mean μ g) atTop (𝓝 (mean μ g)):=tendsto_const_nhds
    have hT:=hconst.add htE
    rw [add_zero] at hT
    exact hT.congr' (hmem.mono (fun _ h=>h.symm))
  have hsec : ∀ᶠ a:ℝ in atTop,
      mean μ (fun x=>f a x^2)=G2+2*c a+d a:=by
    filter_upwards [hf] with a ha
    have heq:(fun x=>f a x^2)=(fun x=>g x^2+2*((f a x-g x)*g x)+(f a x-g x)^2):=by
      funext x; ring
    rw [heq]
    have hcL:=L2.mul_integrable (ha.sub hg) hg
    have hD:Integrable (fun x=>(f a x-g x)^2) μ:=(ha.sub hg).2
    rw [mean_add (f:=fun x=>g x^2+2*((f a x-g x)*g x)) (g:=fun x=>(f a x-g x)^2)
      (hg.2.add (hcL.const_mul 2)) hD,mean_add hg.2 (hcL.const_mul 2),mean_smul]
  have hsecond:Tendsto (fun a:ℝ=>mean μ (fun x=>f a x^2)) atTop (𝓝 G2):=by
    have hconst:Tendsto (fun _:ℝ=>G2) atTop (𝓝 G2):=tendsto_const_nhds
    have hT:=(hconst.add (htC.const_mul (2:ℝ))).add hd
    simp only [mul_zero,add_zero] at hT
    exact hT.congr' (hsec.mono (fun _ h=>h.symm))
  exact hsecond.sub (hmean.pow 2)

#print axioms mean_mul_sq_le
#print axioms verifiedVarianceContinuity
end Pickands
