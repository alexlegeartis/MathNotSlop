import Weak
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section
variable {α:Type} [MeasurableSpace α]

lemma strong_implies_weak {μ:Measure α} {b:α→ℝ≥0} (hb:Measurable b)
    {d:ℝ} (hd:0≤d) {H:ℝ≥0} (h:Bound d μ b H) : WeakBound d μ b H := by
  intro c hc hn
  let E := {x | c<b x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hb
  have B : L d μ (indic E c)≤L d μ b := by
    apply L_mono
    intro x; by_cases hx:x∈E
    · simpa [indic,hx] using (show c<b x from hx).le
    · simp [indic,hx]
  rw [L_indicator hd hE hn] at B
  exact B.trans h

lemma rearr_weak_bound {μ:Measure α} {b:α→ℝ≥0}
    {d:ℝ} (hd:0≤d) {H:ℝ≥0} (h:WeakBound d μ b H)
    {t:ℝ} (ht:0<t) : rearr μ b t≤(H:ℝ≥0∞)*(ENNReal.ofReal t)^(-d) := by
  let u := ENNReal.ofReal t
  have up : 0<u := ENNReal.ofReal_pos.mpr ht
  have uf : u≠∞ := ENNReal.ofReal_ne_top
  by_contra! hbad
  obtain ⟨c,hc,hc'⟩:=exists_between hbad
  have cpos : 0<c := zero_le.trans_lt hc
  have cf : c≠∞ := (hc'.trans_le le_top).ne
  let v := c.toNNReal
  have ev : (v:ℝ≥0∞)=c := ENNReal.coe_toNNReal cf
  have vp : 0<v := by exact_mod_cast (show 0<(v:ℝ≥0∞) by rw [ev]; exact cpos)
  have he : μ {x | c<(b x:ℝ≥0∞)} ≤ u := by
    by_contra! hh
    have H0 := h v vp (show μ {x | v<b x}≠0 by
      have es : {x | v<b x}={x | c<(b x:ℝ≥0∞)} := by ext x; rw [←ev]; exact ENNReal.coe_lt_coe.symm
      rw [es]; exact (up.trans hh).ne')
    have es : {x | v<b x}={x | c<(b x:ℝ≥0∞)} := by ext x; rw [←ev]; exact ENNReal.coe_lt_coe.symm
    rw [ev,es] at H0
    change (H:ℝ≥0∞)*u^(-d)<c at hc
    have H1 : (H:ℝ≥0∞)<c*u^d := by
      rw [ENNReal.rpow_neg,←div_eq_mul_inv] at hc
      exact (ENNReal.div_lt_iff
        (Or.inl (ENNReal.rpow_pos up uf).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg hd uf))).1 hc
    exact (not_lt_of_ge H0) (H1.trans_le (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hh.le hd)))
  have hb : rearr μ b t≤c := sInf_le he
  exact (not_lt_of_ge hb) hc'

/-- The order-isomorphism identity for positive powers and rearrangements,
including infinite rearrangement values. -/
lemma rearr_power (μ:Measure α) (b:α→ℝ≥0) (t:ℝ) {e:ℝ} (he:0<e) :
    rearr μ (powF b e) t=(rearr μ b t)^e := by
  let ϕ:=ENNReal.orderIsoRpow e he
  let S : Set ℝ≥0∞ := {c | μ {x | c<(b x:ℝ≥0∞)} ≤ ENNReal.ofReal t}
  let T : Set ℝ≥0∞ := {c | μ {x | c<(powF b e x:ℝ≥0∞)} ≤ ENNReal.ofReal t}
  have eq (c:ℝ≥0∞) : ϕ c∈T ↔ c∈S := by
    change μ {x | ϕ c<(powF b e x:ℝ≥0∞)} ≤ ENNReal.ofReal t ↔ μ {x | c<(b x:ℝ≥0∞)} ≤ ENNReal.ofReal t
    have H : {x | ϕ c<(powF b e x:ℝ≥0∞)}={x | c<(b x:ℝ≥0∞)} := by
      ext x
      simp only [Set.mem_ofPred_eq,powF,ENNReal.coe_rpow_of_nonneg _ he.le,ϕ,ENNReal.orderIsoRpow_apply,
        ENNReal.rpow_lt_rpow_iff he]
    rw [H]
  have eST : T=ϕ '' S := by
    ext z; constructor
    · intro hz
      refine ⟨ϕ.symm z,(eq _).mp ?_,ϕ.apply_symm_apply z⟩
      rwa [ϕ.apply_symm_apply]
    · rintro ⟨c,hc,rfl⟩
      exact (eq c).mpr hc
  change sInf T=ϕ (sInf S)
  rw [eST,sInf_image,ϕ.map_sInf]
  
/-- Precisely the classical Hardy–Littlewood rearrangement inequality in its
ordinary two-function form (Nie–Yan, J. Inequal. Appl. 2018:78, Lemma 2.1).
No norm estimate or Carlson specialization is an input. -/
def HardyLittlewoodPrior : Prop :=
  ∀ {α:Type} [MeasurableSpace α] (μ:Measure α) [SigmaFinite μ]
    (b h:α→ℝ≥0), Measurable b → Measurable h →
    (∫⁻ x, (b x:ℝ≥0∞)*(h x:ℝ≥0∞) ∂μ) ≤
      ∫⁻ t in Ioi (0:ℝ), rearr μ b t*rearr μ h t ∂volume

theorem rearrange_from_HL (hl:HardyLittlewoodPrior) : RearrangePrior where
  hl := by
    intro α m μ σ b h hb hh e he
    have H := hl μ (powF b e) (powF h e) (measurable_powF hb he.le) (measurable_powF hh he.le)
    simp only [powF,ENNReal.coe_rpow_of_nonneg _ he.le] at H
    -- Re-express the actual measurable functions as powers before using the infimum identity.
    change (∫⁻ x, ((b x:ℝ≥0∞)^e)*((h x:ℝ≥0∞)^e) ∂μ) ≤
      ∫⁻ t in Ioi (0:ℝ), rearr μ (powF b e) t*rearr μ (powF h e) t ∂volume at H
    simp_rw [rearr_power μ b _ he,rearr_power μ h _ he,←ENNReal.mul_rpow_of_nonneg _ _ he.le] at H
    simpa only [ENNReal.coe_mul] using H
  strong := by intro α m μ σ f hf d hd H hh t ht; exact rearr_weak_bound hd (strong_implies_weak hf hd hh) ht
  weak := by intro α m μ σ f hf d hd H hh t ht; exact rearr_weak_bound hd hh ht

end
end Carlson
