import Slow
import Law
import Argmax
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace BKV
noncomputable section
lemma slow_clip (k : ℕ) {m a₀ L : ℝ} (hm : 0<m) (ha : 0<a₀) :
    ∃ l u : ℝ, 0<l ∧ l<a₀ ∧ a₀<u ∧
      ∀ a>0, a∉Icc l u → majorant k (m/2) (2*m) a<L := by
  obtain ⟨b,hb,hb'⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp
    ((majorant_zero k (m/2) (2*m)).eventually (eventually_lt_atBot L))
  obtain ⟨U,hU⟩ := eventually_atTop.1
    ((majorant_top k (half_pos hm) (show 0<2*m by positivity)).eventually (eventually_lt_atBot L))
  let l := min b a₀ / 2
  let u := max U a₀+1
  have hl : 0<l := half_pos (lt_min hb ha)
  have hlb : l<b := (half_lt_self (lt_min hb ha)).trans_le (min_le_left _ _)
  have hla : l<a₀ := (half_lt_self (lt_min hb ha)).trans_le (min_le_right _ _)
  have hau : a₀<u := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hUu : U≤u := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨l,u,hl,hla,hau,?_⟩
  intro a ha' hn
  by_cases h : a<l
  · exact hb' ⟨ha',h.trans hlb⟩
  · have H : u<a := lt_of_not_ge (fun hh => hn ⟨le_of_not_gt h,hh⟩)
    exact hU _ (hUu.trans H.le)
variable {k : ℕ} (μ : Measure (Sample k)) [IsProbabilityMeasure μ]
def globalMax (d : ℕ→ℝ) (n : ℕ) (p : Param k) : Prop :=
  p∈finiteDomain k ∧ IsMaxOn (avgLog μ d n) (finiteDomain k) p
def StrongGlobal (d : ℕ→ℝ) (p₀ : Param k) : Prop :=
  (∀ᶠ n in atTop, ∃ p, globalMax μ d n p) ∧
    ∀ U∈𝓝 p₀,∀ᶠ n in atTop,∀ p,globalMax μ d n p → p∈U
lemma avgLog_cont (hμ : UnitExpLaw μ) (d : ℕ→ℝ) (hd : ∀ i,0<d i)
    {l u : ℝ} (hl : 0<l) (n : ℕ) : ContinuousOn (avgLog μ d n) (box k l u) := by
  unfold avgLog
  exact (continuousOn_finsetSum _ (fun i _ => (logDensity_continuous μ hμ (hd i)).mono
    (fun p hp => box_good hl hp))).div_const _
lemma compact_to_global (hμ : UnitExpLaw μ) (hM : ModelFacts μ) {p₀ : Param k}
    (h₀ : FiniteRates p₀) (d : ℕ→ℝ) (hd : ∀ i,0<d i)
    {l u : ℝ} (hl : 0<l) (hbox : p₀∈box k l u)
    (hu : TendstoUniformlyOn (fun n => avgLog μ d n) (expectedLog μ p₀) atTop (box k l u))
    (hout : ∀ᶠ n in atTop, ∀ p : Param k, FiniteRates p → p∉box k l u →
      avgLog μ d n p<avgLog μ d n p₀) : StrongGlobal μ d p₀ := by
  have hK := box_compact k (u:=u) hl
  have hunique (p : Param k) (hp : p∈box k l u) (hne : p≠p₀) :
      expectedLog μ p₀ p<expectedLog μ p₀ p₀ := by
    obtain ⟨hle,heq⟩ := expectedLog_max μ hμ hM h₀.1 (box_good hl hp)
    exact lt_of_le_of_ne hle (fun h => hne (heq h))
  have hcont := expectedLog_cont μ hμ hM h₀.1 (u:=u) hl
  have hcf : ∀ᶠ n in atTop, ContinuousOn (avgLog μ d n) (box k l u) := Eventually.of_forall (avgLog_cont μ hμ d hd (u:=u) hl :
    ∀ n : ℕ, ContinuousOn (avgLog μ d n) (box k l u))
  have hpos : {p : Param k | ∀ i,0<p.2 i}∈𝓝 p₀ := finite_inside p₀ h₀
  have H (U : Set (Param k)) (hU : U∈𝓝 p₀) :
      ∀ᶠ n in atTop, (∃ p,globalMax μ d n p) ∧ ∀ p,globalMax μ d n p → p∈U := by
    have H' := argmax_all hK hbox hcont hunique hu hcf (inter_mem hpos hU)
    filter_upwards [hout,H'] with n hn hm
    obtain ⟨⟨q,hq,hqmax⟩,hnear⟩ := hm
    have hqf : FiniteRates q := ⟨box_good hl hq,(hnear q hq hqmax).1⟩
    have hqg : globalMax μ d n q := by
      refine ⟨hqf,?_⟩
      intro p hp
      by_cases hp' : p∈box k l u
      · exact hqmax hp'
      · exact (hn p hp hp').le.trans (hqmax hbox)
    refine ⟨⟨q,hqg⟩,?_⟩
    intro p hp
    have hpbox : p∈box k l u := by
      by_contra hb
      exact (not_lt_of_ge (hp.2 h₀)) (hn p hp.1 hb)
    have hpeq : IsMaxOn (avgLog μ d n) (box k l u) p := by
      intro y hy
      change avgLog μ d n y≤avgLog μ d n p
      exact (show avgLog μ d n y≤avgLog μ d n q from hqmax hy).trans (hp.2 hqf)
    exact (hnear p hpbox hpeq).2
  exact ⟨(H Set.univ univ_mem).mono fun _ h => h.1,fun U hU => (H U hU).mono fun _ h => h.2⟩
/-- Classical iid SLLN and the uniform strong law of large numbers for
    compact parameter sets and Carathéodory integrands with an integrable
    envelope (Shapiro–Dentcheva–Ruszczynski Thm 9.60). The input is generic in
    the test functions and compact set; the likelihood is not privileged. -/
structure IIDLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ)
    (d : Ω→ℕ→ℝ) (k : ℕ) : Prop where
  measurable : ∀ i, Measurable (fun ω => d ω i)
  marginal : ∀ i, Measure.map (fun ω => d ω i) P=ν
  strong : ∀ f : ℝ→ℝ, Measurable f → Integrable f ν →
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i∈Finset.range n,f (d ω i))/n) atTop (𝓝 (∫ x,f x ∂ν))
  uniform : ∀ (K : Set (Param k)) (f : Param k→ℝ→ℝ) (E : ℝ→ℝ),
    IsCompact K → (∀ p∈K,Measurable (f p)) →
    (∀ x, ContinuousOn (fun p => f p x) K) →
    Integrable E ν → (∀ᵐ x ∂ν,∀ p∈K, |f p x|≤E x) →
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n p => (∑ i∈Finset.range n,f p (d ω i))/n) (fun p=>∫ x,f p x ∂ν) atTop K
/-- Eventual global maximum likelihood existence and simultaneous strong
    consistency over all positive sorted rates, in reciprocal coordinates. -/
theorem unrestricted_mle {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hμ : UnitExpLaw μ) (hM : ModelFacts μ) {p₀ : Param k} (h₀ : FiniteRates p₀)
    (d : Ω→ℕ→ℝ) (hiid : IIDLaw P (obsLaw μ p₀) d k) :
    ∀ᵐ ω ∂P, StrongGlobal μ (d ω) p₀ := by
  letI : IsProbabilityMeasure (obsLaw μ p₀) := hM.prob _ h₀.1
  let m := ∫ x,x ∂obsLaw μ p₀
  let L := expectedLog μ p₀ p₀-1
  have hm : 0<m := mean_positive μ hM h₀.1
  obtain ⟨l,u,hl,hla,hau,hclip⟩ := slow_clip k hm h₀.1.1 (L:=L)
  have hbox : p₀∈box k l u := ⟨⟨hla.le,hau.le⟩,h₀.1.2⟩
  have hpos : ∀ᵐ ω ∂P,∀ i,0<d ω i := by
    apply ae_all_iff.2
    intro i
    have H := obs_positive μ p₀
    rw [←hiid.marginal i] at H
    exact (ae_map_iff (hiid.measurable i).aemeasurable (measurableSet_lt measurable_const measurable_id)).mp H
  have hmean := hiid.strong id measurable_id (hM.first _ h₀.1).1
  have htrue := hiid.strong (logDensity μ p₀) (logDensity_measurable μ hμ h₀.1) (log_integrable μ hμ hM h₀.1 h₀.1)
  have hunif := hiid.uniform (box k l u) (logDensity μ) (envelope k l u) (box_compact k hl)
    (fun p hp => logDensity_measurable μ hμ (box_good hl hp))
    (fun x => by
      by_cases hx : 0<x
      · exact (logDensity_continuous μ hμ hx).mono (fun p hp=>box_good hl hp)
      · have he : (fun p : Param k => logDensity μ p x)=(fun _=>0) := by funext p; simp [logDensity,density,hx]
        rw [he]; exact continuousOn_const)
    (envelope_integrable _ _ _ _ (hM.first _ h₀.1).1 (obs_logmin μ hμ h₀.1))
    ((obs_positive μ p₀).mono fun x hx p hp => log_envelope μ hμ hl hp hx)
  filter_upwards [hpos,hmean,htrue,hunif] with ω ho hme htr hu
  apply compact_to_global μ hμ hM h₀ (d ω) ho hl hbox hu
  have hme' : Tendsto (mean (d ω)) atTop (𝓝 m) := hme
  have htr' : Tendsto (fun n => avgLog μ (d ω) n p₀) atTop (𝓝 (expectedLog μ p₀ p₀)) := htr
  filter_upwards [hme'.eventually_const_lt (show m/2<m by linarith),
    hme'.eventually_lt_const (show m<2*m by linarith),htr'.eventually_const_lt (show L<expectedLog μ p₀ p₀ by unfold L; linarith),
    eventually_gt_atTop (0:ℕ)] with n hnlo hnhi hntr hn p hp hnot
  have ha : p.1∉Icc l u := fun h => hnot ⟨h,hp.1.2⟩
  exact ((avgLog_upper μ hμ (d ω) hn ho hp.1).trans
    (upper_majorant k (half_pos hm) ⟨hnlo.le,hnhi.le⟩ hp.1.1)).trans_lt
    ((hclip p.1 hp.1.1 ha).trans hntr)
lemma global_selection_rates {d : ℕ→ℝ} {p₀ : Param k} (h₀ : FiniteRates p₀)
    (h : StrongGlobal μ d p₀) {q : ℕ→Param k}
    (hq : ∀ᶠ n in atTop, globalMax μ d n (q n)) :
    Tendsto (fun n => rates (q n)) atTop (𝓝 (rates p₀)) := by
  have H : Tendsto q atTop (𝓝 p₀) := by
    apply tendsto_def.2
    intro U hU
    filter_upwards [h.2 U hU,hq] with n hn hq
    exact hn _ hq
  exact (rates_cont h₀).tendsto.comp H
end
end BKV
