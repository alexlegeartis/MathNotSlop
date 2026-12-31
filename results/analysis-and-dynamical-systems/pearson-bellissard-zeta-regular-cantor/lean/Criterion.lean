import DensityLow
import Level
import Null
open Set Filter Function MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section
variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) (μ : Measure C) {s : ℝ} [OuterRegular μ]

theorem on_density_level (hs : 0<s) {A : Set C} (hA : MeasurableSet A)
    {c : ℝ≥0∞} (hc : 0<c) (hcf : c<∞) (hL : ∀ x∈A,L T μ s x=c) :
    μ A=c*(μH[s] : Measure C) A := by
  apply level_mass hc hcf
  · intro q hq hqc
    exact high_comparison T μ s hq (hqc.trans hcf) (fun x hx=>by rw [hL x hx]; exact hqc)
  · intro q hcq hqf
    exact low_comparison T μ hs hA (hc.trans hcq) hqf (fun x hx=>by rw [hL x hx]; exact hcq)

-- Necessity: if μ is a finite positive multiple of Hausdorff measure, both
-- kinds of points where density differs from that multiplier have zero mass.
theorem proportional_implies_level [IsFiniteMeasure μ] (hs : 0<s)
    {c : ℝ≥0∞} (hc : 0<c) (hcf : c<∞) (hprop : μ=c•(μH[s] : Measure C)) :
    μ {x | L T μ s x≠c}=0 ∧ (μH[s] : Measure C) {x | L T μ s x=0}=0 := by
  let lam : Measure C := μH[s]
  have hμ : ∀ A : Set C,μ A=c*lam A := by
    intro A
    have hh := congrArg (fun M : Measure C=>M A) hprop
    simpa [lam,Measure.smul_apply,smul_eq_mul] using hh
  have hf : ∀ A : Set C,lam A<∞ := by
    intro A
    by_contra! h
    have he : lam A=∞ := top_le_iff.mp h
    have hh := hμ A
    rw [he,ENNReal.mul_top hc.ne'] at hh
    exact (measure_ne_top μ A) hh
  have highnull : ∀ (A : Set C) (q : ℝ≥0∞),c<q→q<∞→(∀ x∈A,q<L T μ s x)→lam A=0 := by
    intro A q hcq hqf hA
    have hh := high_comparison T μ s (hc.trans hcq) hqf hA
    change q*lam A≤μ A at hh
    rw [hμ A] at hh
    by_contra hn
    exact not_le_of_gt hcq ((ENNReal.mul_le_mul_iff_left hn (hf A).ne).mp hh)
  have lownull : ∀ (A : Set C) (q : ℝ≥0∞),MeasurableSet A→0<q→q<c→(∀ x∈A,L T μ s x<q)→lam A=0 := by
    intro A q hAm hq hqc hA
    have hh := low_comparison T μ hs hAm hq (hqc.trans hcf) hA
    change μ A≤q*lam A at hh
    rw [hμ A] at hh
    by_contra hn
    exact not_le_of_gt hqc ((ENNReal.mul_le_mul_iff_left hn (hf A).ne).mp hh)
  let H : ℕ→Set C := fun n=>{x | c+rho n<L T μ s x}
  have Hnull (n : ℕ) : μ (H n)=0 := by
    have h := highnull (H n) (c+rho n) (ENNReal.lt_add_right hcf.ne (rho_pos n).ne')
      (ENNReal.add_lt_top.mpr ⟨hcf,ENNReal.ofReal_lt_top⟩) (fun _ hx=>hx)
    rw [hμ _,h,mul_zero]
  have hhigh : μ {x | c<L T μ s x}=0 := by
    apply measure_mono_null _ (measure_iUnion_null Hnull)
    intro x hx
    have ht : Tendsto (fun n=>c+rho n) atTop (𝓝 c) := by
      simpa using tendsto_const_nhds.add rho_zero
    obtain ⟨n,hn⟩:=(ht.eventually (gt_mem_nhds hx)).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  let b : ℕ→ℝ≥0∞ := fun n=>c/(1+rho n)
  have hbpos (n : ℕ) : 0<b n :=
    ENNReal.div_pos hc.ne' (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩).ne
  have hb_lt (n : ℕ) : b n<c := by
    unfold b
    apply (ENNReal.div_lt_iff (.inl (by positivity)) (.inl (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩).ne)).mpr
    rw [mul_add,mul_one]
    exact ENNReal.lt_add_right hcf.ne (mul_ne_zero hc.ne' (rho_pos n).ne')
  let B : ℕ→Set C := fun n=>{x | L T μ s x<b n}
  have Bnull (n : ℕ) : μ (B n)=0 := by
    have h := lownull (B n) (b n) (measurableSet_lt (L_measurable T μ s) measurable_const)
      (hbpos n) (hb_lt n) (fun _ hx=>hx)
    rw [hμ _,h,mul_zero]
  have hlow : μ {x | L T μ s x<c}=0 := by
    apply measure_mono_null _ (measure_iUnion_null Bnull)
    intro x hx
    have hden : Tendsto (fun n=>1+rho n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add rho_zero
    have ht : Tendsto b atTop (𝓝 c) := by
      simpa [b] using ENNReal.Tendsto.const_div hden (a:=c) (.inl ENNReal.one_ne_top)
    obtain ⟨n,hn⟩:=(ht.eventually (lt_mem_nhds hx)).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  constructor
  · apply measure_mono_null _ (measure_union_null hlow hhigh)
    intro x hx
    rcases lt_or_gt_of_ne hx with h|h
    · exact Or.inl h
    · exact Or.inr h
  · exact lownull _ (b 0) (measurableSet_eq_fun (L_measurable T μ s) measurable_const)
      (hbpos 0) (hb_lt 0) (fun x hx=>by rw [hx]; exact hbpos 0)

-- Sufficiency: the two comparisons identify the measure on the constant
-- density set, and the zero-density hypothesis exactly excludes extra
-- Hausdorff mass on the μ-null complement.
theorem level_implies_proportional (hs : 0<s) {c : ℝ≥0∞} (hc : 0<c) (hcf : c<∞)
    (hL : μ {x | L T μ s x≠c}=0) (hz : (μH[s] : Measure C) {x | L T μ s x=0}=0) :
    μ=c•(μH[s] : Measure C) := by
  let E : Set C := {x | L T μ s x=c}
  have hE : MeasurableSet E := measurableSet_eq_fun (L_measurable T μ s) measurable_const
  have hμ : μ Eᶜ=0 := hL
  have hlam : (μH[s] : Measure C) Eᶜ=0 := null_transfer T μ s hμ hz
  apply Measure.ext
  intro A hAm
  have hh := on_density_level T μ hs (hAm.inter hE) hc hcf (fun _ hx=>hx.2)
  rw [measure_inter_conull hμ,measure_inter_conull hlam] at hh
  simpa [Measure.smul_apply,smul_eq_mul] using hh

-- The precise iff for every positive finite multiplier. For probability μ,
-- being such a multiple is exactly normalized positive finite Hausdorff mass.
theorem normalized_density_criterion [IsFiniteMeasure μ] (hs : 0<s) {c : ℝ≥0∞}
    (hc : 0<c) (hcf : c<∞) :
    μ=c•(μH[s] : Measure C) ↔
      μ {x | L T μ s x≠c}=0 ∧ (μH[s] : Measure C) {x | L T μ s x=0}=0 :=
  ⟨proportional_implies_level T μ hs hc hcf,
    fun h=>level_implies_proportional T μ hs hc hcf h.1 h.2⟩

theorem normalization_equiv [IsProbabilityMeasure μ] :
    (∃ c : ℝ≥0∞,0<c ∧ c<∞ ∧ μ=c•(μH[s] : Measure C)) ↔
    0<(μH[s] : Measure C) (Set.univ : Set C) ∧
    (μH[s] : Measure C) (Set.univ : Set C)<∞ ∧
    μ=((μH[s] : Measure C) (Set.univ : Set C))⁻¹•(μH[s] : Measure C) := by
  let lam : Measure C := μH[s]
  constructor
  · rintro ⟨c,hc,hcf,h⟩
    have he := congrArg (fun M : Measure C=>M univ) h
    change μ univ=(c•lam) univ at he
    rw [measure_univ,Measure.smul_apply,smul_eq_mul] at he
    have hp : 0<lam univ := by
      by_contra! h0
      have hh : lam univ=0 := le_bot_iff.mp h0
      rw [hh,mul_zero] at he; exact one_ne_zero he
    have hf : lam univ<∞ := by
      by_contra! hh
      have hh' : lam univ=∞ := top_le_iff.mp hh
      rw [hh',ENNReal.mul_top hc.ne'] at he; exact ENNReal.one_ne_top he
    have hci : c=(lam univ)⁻¹ := by
      have hh := congrArg (fun r : ℝ≥0∞=>r*(lam univ)⁻¹) he
      rw [one_mul,mul_assoc,ENNReal.mul_inv_cancel hp.ne' hf.ne,mul_one] at hh
      exact hh.symm
    exact ⟨hp,hf,by rwa [←hci]⟩
  · rintro ⟨hp,hf,h⟩
    exact ⟨(lam univ)⁻¹,ENNReal.inv_pos.mpr hf.ne,ENNReal.inv_lt_top.mpr hp,h⟩

theorem normalized_Hausdorff_iff [IsProbabilityMeasure μ] (hs : 0<s) :
    (0<(μH[s] : Measure C) (Set.univ : Set C) ∧
      (μH[s] : Measure C) (Set.univ : Set C)<∞ ∧
      μ=((μH[s] : Measure C) (Set.univ : Set C))⁻¹•(μH[s] : Measure C)) ↔
    (∃ c : ℝ≥0∞,0<c ∧ c<∞ ∧ μ {x | L T μ s x≠c}=0 ∧
      (μH[s] : Measure C) {x | L T μ s x=0}=0) := by
  rw [←normalization_equiv (μ:=μ) (s:=s)]
  constructor
  · rintro ⟨c,hc,hcf,h⟩
    exact ⟨c,hc,hcf,(normalized_density_criterion T μ hs hc hcf).mp h⟩
  · rintro ⟨c,hc,hcf,h⟩
    exact ⟨c,hc,hcf,(normalized_density_criterion T μ hs hc hcf).mpr h⟩

#print axioms normalized_density_criterion
#print axioms normalized_Hausdorff_iff
end
end PB
