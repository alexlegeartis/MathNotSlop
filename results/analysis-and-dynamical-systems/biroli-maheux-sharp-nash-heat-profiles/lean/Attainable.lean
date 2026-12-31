import SumNash
open Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
universe u
def NashLower (a : ℝ) (N : ℝ→ℝ) : Prop :=
  ∃ l>0, ∀ᶠ x in atTop, l*NashOrder a x≤N x
def HeatUpper (γ : ℝ) (c : ℝ→ℝ) : Prop :=
  ∃ k>0, ∀ᶠ t : ℝ in 𝓝[>]0, c t≤Real.exp (Real.exp (k*t^(-γ)))

-- Coulhon's previously established implications (source (1.6),(1.11),
-- specialized to the displayed double-exponential powers on pp206–207).
structure CoulhonFacts where
  lower : ∀ (α : Type u) [MeasurableSpace α] (M : FormModel α) (γ : ℝ), 0<γ →
    Ultracontractive M → SharpDoubleOrder γ (modelHeat M) → NashLower γ⁻¹ (modelNash M)
  upper : ∀ (α : Type u) [MeasurableSpace α] (M : FormModel α) (a : ℝ), 1<a →
    Ultracontractive M → SharpNash a (modelNash M) → HeatUpper (a-1)⁻¹ (modelHeat M)

theorem nash_exponent_le {a b : ℝ} {N : ℝ→ℝ} (hA : SharpNash a N) (hB : NashLower b N) :
    b≤a := by
  obtain ⟨lA,hlA,uA,huA,hA⟩ := hA
  obtain ⟨lB,hlB,hB⟩ := hB
  have he := Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop
  by_contra hn
  have hba : 0<b-a := sub_pos.mpr (lt_of_not_ge hn)
  have hh : Tendsto (fun r : ℝ => r^(b-a)) atTop atTop := tendsto_rpow_atTop hba
  have hf : ∀ᶠ r : ℝ in atTop, r^(b-a)>uA/lB := (tendsto_atTop.1 hh) (uA/lB+1) |>.mono (fun r h => by linarith)
  obtain ⟨r,hr,h1,h2,h3⟩ := ((eventually_gt_atTop (0:ℝ)).and ((he.eventually hA).and ((he.eventually hB).and hf))).exists
  have hA' := h1.2
  have hB' := h2
  change lB*NashOrder b (Real.exp (Real.exp r))≤N (Real.exp (Real.exp r)) at hB'
  change N (Real.exp (Real.exp r))≤uA*NashOrder a (Real.exp (Real.exp r)) at hA'
  have h := hB'.trans hA'
  simp only [NashOrder,Real.log_exp] at h
  have hpos : 0<Real.exp (Real.exp r)*Real.exp r := by positivity
  have h' : lB*r^b≤uA*r^a := by
    apply (mul_le_mul_iff_right₀ hpos).1
    nlinarith only [h]
  have hrp := Real.rpow_pos_of_pos hr a
  rw [Real.rpow_sub hr] at h3
  have hq := (lt_div_iff₀ hrp).1 h3
  -- direct multiplication of the first comparison by positive lB
  have hh' := mul_lt_mul_of_pos_left hq hlB
  have heq : lB*(uA/lB*r^a)=uA*r^a := by field_simp [hlB.ne'] <;> ring
  rw [heq] at hh'
  exact (not_lt_of_ge h') hh'

theorem heat_exponent_le {γ δ : ℝ} {c : ℝ→ℝ} (hγ : SharpDoubleOrder γ c) (hδ : HeatUpper δ c) : γ≤δ := by
  obtain ⟨l,hl,u,hu,h⟩ := hγ
  obtain ⟨k,hk,hkE⟩ := hδ
  by_contra hn
  have hp : -(γ-δ)<0 := by linarith
  have hh := tendsto_rpow_neg_nhdsGT_zero hp
  have hf : ∀ᶠ t : ℝ in 𝓝[>]0, k/l<t^(-(γ-δ)) :=
    (tendsto_atTop.1 hh) (k/l+1) |>.mono (fun t h => by linarith)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>]0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,h1,h2,h3⟩ := (hpos.and (h.and (hkE.and hf))).exists
  change 0<t at ht
  have hpow := Real.exp_le_exp.mp (Real.exp_le_exp.mp (h1.1.trans h2))
  rw [show -(γ-δ)=(-γ)-(-δ) by ring,Real.rpow_sub ht] at h3
  have hq := (lt_div_iff₀ (Real.rpow_pos_of_pos ht (-δ))).1 h3
  have hp' := mul_lt_mul_of_pos_left hq hl
  have heq : l*(k/l*t^(-δ))=k*t^(-δ) := by field_simp [hl.ne'] <;> ring
  rw [heq] at hp'
  exact (not_lt_of_ge hpow) hp'

theorem attainable_necessary (K : CoulhonFacts.{u}) {α : Type u} [MeasurableSpace α] (M : FormModel α)
    (a γ : ℝ) (ha : 0<a) (hγ : 0<γ) (hu : Ultracontractive M)
    (hN : SharpNash a (modelNash M)) (hH : SharpDoubleOrder γ (modelHeat M)) :
    a⁻¹≤γ ∧ (1<a → γ≤(a-1)⁻¹) := by
  have h := nash_exponent_le hN (K.lower α M γ hγ hu hH)
  have h1 : a⁻¹≤γ := by
    rw [←one_div] at h ⊢
    apply (div_le_iff₀ ha).2
    have := (div_le_iff₀ hγ).1 h
    nlinarith
  exact ⟨h1,fun ha' => heat_exponent_le hH (K.upper α M a ha' hu hN)⟩

structure DirectSumFacts where
  build : ∀ (A : FormModel ℕ) (B : FormModel Omega), Nonempty (SumRealization A B)

theorem max_heat_order {a γ : ℝ} {c d : ℝ→ℝ} (ha : a≤γ) (hc : SharpDoubleOrder a c)
    (hd : SharpDoubleOrder γ d) :
    SharpDoubleOrder γ (fun t => max (c t) (d t)) := by
  obtain ⟨lc,hlc,uc,huc,hc⟩ := hc
  obtain ⟨ld,hld,ud,hud,hd⟩ := hd
  refine ⟨ld,hld,max uc ud,huc.trans_le (le_max_left _ _),?_⟩
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>]0, t<1 := (tendsto_order.mp (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).2 1 (by norm_num)
  filter_upwards [hc,hd,ht1,self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t h1 h2 h3 ht
  change 0<t at ht
  change t<1 at h3
  constructor
  · exact h2.1.trans (le_max_right _ _)
  · apply max_le
    · refine h1.2.trans ?_
      apply Real.exp_le_exp.mpr
      apply Real.exp_le_exp.mpr
      have hpow : t^(-a)≤t^(-γ) := Real.rpow_le_rpow_of_exponent_ge ht h3.le (by linarith)
      exact mul_le_mul (le_max_left _ _) hpow (Real.rpow_nonneg ht.le _) (huc.le.trans (le_max_left _ _))
    · refine h2.2.trans ?_
      apply Real.exp_le_exp.mpr
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)

theorem attainable_sufficient (K : ClassicalConstructions) (D : DirectSumFacts) (a γ : ℝ)
    (ha : 0<a) (hγ : 0<γ) (hlo : a⁻¹≤γ) (hhi : 1<a → γ≤(a-1)⁻¹) :
    ∃ M : FormModel (Sum ℕ Omega), Ultracontractive M ∧ SharpNash a (modelNash M) ∧ SharpDoubleOrder γ (modelHeat M) := by
  let b := 1+γ⁻¹
  have hbp : 1<b := by dsimp [b]; linarith [inv_pos.mpr hγ]
  have hab : a≤b := by
    by_cases h : a≤1
    · linarith
    have h' : 1<a := lt_of_not_ge h
    have hh := hhi h'
    rw [←one_div] at hh
    have hmul := (le_div_iff₀ (show 0<a-1 by linarith)).1 hh
    dsimp [b]
    rw [←one_div]
    have hq := (le_div_iff₀ hγ).2 (show (a-1)*γ≤1 by nlinarith)
    linarith
  obtain ⟨A⟩ := K.atomic a ha
  obtain ⟨B⟩ := K.product b (by linarith)
  obtain ⟨S⟩ := D.build A.M B.M
  have hA := atomic_actual a ha A
  have hB := product_actual b hbp B
  have hγeq : (b-1)⁻¹=γ := by dsimp [b]; rw [add_sub_cancel_left,inv_inv]
  have hB' : SharpDoubleOrder γ (modelHeat B.M) := by simpa only [hγeq] using hB.2.2.2.2
  have hsum : ∀ t>0, BddAbove (modelHeatSet S.M t) ∧
      modelHeat S.M t=max (modelHeat A.M t) (modelHeat B.M t) := fun t ht =>
    sum_heat S t ht.le (hA.1 t ht) (hB.1 t ht)
  refine ⟨S.M,fun t ht => (hsum t ht).1,sum_nash S a b ha hab hA.2.1 hB.2.2.1,?_⟩
  obtain ⟨l,hl,u,hu,hh⟩ := max_heat_order hlo hA.2.2.2 hB'
  refine ⟨l,hl,u,hu,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t h ht
  rwa [(hsum t ht).2]
end BM

