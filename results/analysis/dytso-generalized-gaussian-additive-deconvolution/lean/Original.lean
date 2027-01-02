import Result
noncomputable section
open MeasureTheory Set Filter Topology
namespace DG
def phi (p t : ℝ) : ℂ := charFun (law p (1/2)) t

/-- Literal source ratio must agree with the characteristic function on every point
    where its denominator is nonzero. The characteristic function itself provides
    the proposed continuous extension. -/
def RatioCF (p q α : ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    ∀ t : ℝ, phi p t ≠ 0 → charFun ν t = phi q (α*t)/phi p t

theorem phi_scale {p : ℝ} (hp : 0<p) (t : ℝ) :
    phi p t = charFun (law p 1) (t/root p (1/2)) := by
  unfold phi
  rw [←CF_real,CF_scale hp (by norm_num : (0:ℝ)<1/2),←Complex.ofReal_div,CF_real]

theorem product_extension {p q b : ℝ} (hp : 2<p) (hq : 0<q)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∀ t : ℝ, charFun (law p 1) t ≠ 0 →
      charFun (law q 1) (b*t)=charFun (law p 1) t*charFun ν t) :
    ∀ t : ℝ, charFun (law q 1) (b*t)=charFun (law p 1) t*charFun ν t := by
  letI : IsProbabilityMeasure (law p 1) := law_prob (by linarith : 0<p) zero_lt_one
  letI : IsProbabilityMeasure (law q 1) := law_prob hq zero_lt_one
  intro t
  have hn : ∀ᶠ u in 𝓝[≠] t, charFun (law p 1) u ≠ 0 := by
    filter_upwards [real_nonzero_punctured hp t] with u hu
    rw [←CF_real,CF_law (by linarith : 0<p) zero_lt_one]
    exact div_ne_zero hu (Complex.ofReal_ne_zero.mpr (mass_pos (by linarith : 0<p) zero_lt_one).ne')
  have e : (fun u : ℝ => charFun (law q 1) (b*u)) =ᶠ[𝓝[≠] t]
      (fun u => charFun (law p 1) u*charFun ν u) := hn.mono h
  have c1 : Continuous (fun u : ℝ => charFun (law q 1) (b*u)) :=
    continuous_charFun.comp (continuous_id.const_mul b)
  have c2 : Continuous (fun u : ℝ => charFun (law p 1) u*charFun ν u) :=
    continuous_charFun.mul continuous_charFun
  have l1 : Tendsto (fun u : ℝ => charFun (law q 1) (b*u)) (𝓝[≠] t)
      (𝓝 (charFun (law q 1) (b*t))) :=
    c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun u : ℝ => charFun (law p 1) u*charFun ν u) (𝓝[≠] t)
      (𝓝 (charFun (law p 1) t*charFun ν t)) :=
    c2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique l1 (l2.congr' e.symm)

theorem normalized_product_of_ratio {p q α : ℝ} (hp : 2<p) (hq : 0<q) (h : RatioCF p q α) :
    ProductCF p q (α*root p (1/2)/root q (1/2)) := by
  obtain ⟨ν,hν,h⟩ := h
  letI : IsProbabilityMeasure ν := hν
  let rp := root p (1/2)
  let rq := root q (1/2)
  have hpa : 0<rp := root_pos p (by norm_num)
  have hqa : 0<rq := root_pos q (by norm_num)
  let η := ν.map (fun t => rp*t)
  letI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map (by fun_prop)
  refine ⟨η,inferInstance,product_extension hp hq η ?_⟩
  intro t ht
  have hpv : phi p (rp*t)=charFun (law p 1) t := by
    rw [phi_scale (by linarith : 0<p)]
    change charFun (law p 1) (rp*t/rp)=_
    rw [mul_comm,mul_div_cancel_right₀ _ hpa.ne']
  have hqv : phi q (α*(rp*t))=charFun (law q 1) ((α*rp/rq)*t) := by
    rw [phi_scale hq]
    change charFun (law q 1) (α*(rp*t)/rq)=_
    congr 1
    ring
  have E := h (rp*t) (by rw [hpv]; exact ht)
  rw [hpv,hqv] at E
  have E' := (eq_div_iff ht).mp E
  change charFun (law q 1) ((α*rp/rq)*t)=charFun (law p 1) t * charFun η t
  change charFun (law q 1) ((α*rp/rq)*t)=charFun (law p 1) t *
    charFun (ν.map (fun x => rp*x)) t
  rw [charFun_map_mul,mul_comm (charFun (law p 1) t)]
  exact E'.symm

/-- Conjecture 1 (2017) / Conjecture 2 (2018), including the continuous-extension issue. -/
theorem conjecture_false (A : TailInput) (Z : FirstZeroInput) (H : HadamardInput)
    (R : PolyaInput) (S : SenoufInput) {p q α : ℝ}
    (hq : 2<q) (hpq : q≤p) (hα : 1<α) : ¬ RatioCF p q α := by
  intro h
  have hp : 2<p := hq.trans_le hpq
  have ha : (0:ℝ)<1/2 := by norm_num
  have hβ : 0 < α*root p (1/2)/root q (1/2) :=
    div_pos (mul_pos (by linarith) (root_pos p ha)) (root_pos q ha)
  have strict (e : p=q) : 1 < α*root p (1/2)/root q (1/2) := by
    subst q
    rw [mul_div_cancel_right₀ _ (root_pos p ha).ne']
    exact hα
  exact no_product A Z H R S hq hpq hβ strict (normalized_product_of_ratio hp (by linarith) h)
end DG
