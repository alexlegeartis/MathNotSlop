import Regeneration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open MeasureTheory Set Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace HJ
def phi (m : ℕ) (θ : ℝ) : ℝ := ∏ i∈range (m-1), ((i:ℝ)+1)/((i:ℝ)+1-θ)
def rate (m : ℕ) (θ : ℝ) : ℝ := (Real.log (m:ℝ)+Real.log (phi m θ))/θ
def MinPoint (m : ℕ) (θ : ℝ) : Prop :=
  0<θ ∧ θ<1 ∧ ∀ x, 0<x → x<1 → rate m θ≤rate m x

lemma phi_ge_one (m : ℕ) {θ : ℝ} (hθ : 0<θ) (hθ1 : θ<1) : 1≤phi m θ := by
  apply Finset.one_le_prod
  intro i hi
  have H : 0<(i:ℝ)+1-θ := by linarith [show 0≤(i:ℝ) by positivity]
  apply (le_div_iff₀ H).2
  linarith
lemma rate_pos {m : ℕ} (hm : 2≤m) {θ : ℝ} (hθ : 0<θ) (hθ1 : θ<1) : 0<rate m θ := by
  unfold rate
  apply div_pos _ hθ
  have H : (1:ℝ)<m := by exact_mod_cast (show 1<m by omega)
  exact add_pos_of_pos_of_nonneg (Real.log_pos H) (Real.log_nonneg (phi_ge_one m hθ hθ1))
lemma rate_exp {m : ℕ} (hm : 2≤m) {θ : ℝ} (hθ : 0<θ) (hθ1 : θ<1) :
    Real.exp (θ*rate m θ) = (m:ℝ)*phi m θ := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hp : 0<phi m θ := lt_of_lt_of_le zero_lt_one (phi_ge_one m hθ hθ1)
  unfold rate
  rw [show θ*((Real.log (m:ℝ)+Real.log (phi m θ))/θ)=Real.log (m:ℝ)+Real.log (phi m θ) by field_simp,
    Real.exp_add,Real.exp_log hm',Real.exp_log hp]

-- Known single-vertex and fixed-path laws, directly from HJ §7.2.
-- The root conditional survival identity retains the actual common fertility delay.
structure BirthFacts {m : ℕ} (μ : Measure (Sample m)) : Prop where
  product : ProductLaw μ
  path_integrable : ∀ w : Word m, Integrable (fun a => birth a w) μ
  path_mgf : ∀ w : Word m, ∀ θ, 0<θ → θ<1 →
    Integrable (fun a => Real.exp (θ*birth a w)) μ ∧
      (∫ a, Real.exp (θ*birth a w) ∂μ)= (phi m θ)^w.length
  path_atomless : ∀ w : Word m, w≠[] → ∀ x : ℝ, μ.real {a | birth a w=x}=0
  root_conditional : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∀ᵐ s ∂ν, 0≤s) ∧ ∀ t≥0,
      μ.real {a : Sample m | ∀ i : Fin m, t<(a [] i : ℝ)} =
        ∫ s, Real.exp (-((m:ℝ)*max (t-s) 0)) ∂ν

-- HJ Th.13.25, Eq.13.85, Lem.13.28 and Ex.13.35, in inverse
-- generation-birth-time form; only the lower side is used.
def SaturationLaw {m} (hm : 0<m) (μ : Measure (Sample m)) (v : ℝ) : Prop :=
  ∀ c, 0<c → c<v →
    Tendsto (fun k : ℕ => μ.real {a | c*(k:ℝ)≤M hm k a}) atTop (𝓝 1)

lemma words_card (m r : ℕ) : (words m r).card=m^r := by
  unfold words
  rw [Finset.card_image_of_injective _ List.ofFn_injective,Finset.card_univ,Fintype.card_pi]
  simp

lemma M_integrable {m} {μ : Measure (Sample m)} (facts : BirthFacts μ) (hm : 0<m) (r : ℕ) :
    Integrable (M hm r) μ := by
  have H : Integrable (fun a : Sample m => ∑ w∈words m r, birth a w) μ :=
    integrable_finsetSum _ (fun w _ => facts.path_integrable w)
  apply H.mono_nonneg (M_meas hm r).aestronglyMeasurable
    (Eventually.of_forall (M_nonneg hm r))
  apply Eventually.of_forall
  intro a
  exact Finset.single_le_sum (f:=fun w => birth a w) (fun w _ => birth_nonneg a w)
    (mem_words.mpr (latest_len hm r a))
lemma M_atomless {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (hm : 0<m) {r : ℕ} (hr : 0<r) (x : ℝ) :
    μ.real {a | M hm r a=x}=0 := by
  have H : {a | M hm r a=x}⊆⋃ w∈words m r, {a | birth a w=x} := by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨latest hm r a,Set.mem_iUnion.mpr ⟨mem_words.mpr (latest_len hm r a),ha⟩⟩
  apply le_antisymm _ measureReal_nonneg
  apply (measureReal_mono H (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro w hw
  apply facts.path_atomless w _ x
  intro he
  have hlen := mem_words.mp hw
  simp [he] at hlen
  omega

lemma mark_integrable {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ] :
    Integrable (mark (m:=m)) μ :=
  (integrable_const (1:ℝ)).mono_nonneg mark_meas.aestronglyMeasurable
    (Eventually.of_forall fun a => (mark_pos a).le) (Eventually.of_forall mark_le_one)
lemma mark_mean_pos {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ] :
    0 < ∫ a, mark a ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun a => (mark_pos a).le) mark_integrable).2
  have H : Function.support (mark (m:=m))=univ := by ext a; simp [ne_of_gt (mark_pos a)]
  simp [H]

lemma event_integral_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω→ℝ} {S : Set Ω} (hf : Integrable f μ)
    (hS : MeasurableSet S) {b : ℝ} (hfn : ∀ a,0≤f a) (H : ∀ a∈S,b≤f a) :
    μ.real S*b≤∫ a,f a ∂μ := by
  change μ.real S • b ≤ _
  rw [←integral_indicator_const b hS]
  apply integral_mono ((integrable_const b).indicator hS) hf
  intro a
  by_cases ha : a∈S
  · rw [indicator_of_mem ha]; exact H a ha
  · rw [indicator_of_notMem ha]; exact hfn a

lemma path_tail {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (w : Word m) {θ : ℝ} (hθ : 0<θ) (hθ1 : θ<1) (x : ℝ) :
    μ.real {a | x<birth a w}≤(phi m θ)^w.length*Real.exp (-(θ*x)) := by
  let S := {a : Sample m | x<birth a w}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (birth_meas w)
  obtain ⟨hint,hmgf⟩ := facts.path_mgf w θ hθ hθ1
  have HL := event_integral_lower hint hS (b:=Real.exp (θ*x)) (fun _ => (Real.exp_pos _).le)
    (fun a ha => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt ha) hθ.le))
  rw [hmgf] at HL
  have H := (le_div_iff₀ (Real.exp_pos (θ*x))).mpr HL
  simpa only [Real.exp_neg,div_eq_mul_inv] using H

lemma M_tail {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (hm : 0<m) (k : ℕ) {θ : ℝ} (hθ : 0<θ) (hθ1 : θ<1) (x : ℝ) :
    μ.real {a | x<M hm k a}≤((m:ℝ)*phi m θ)^k*Real.exp (-(θ*x)) := by
  have H : {a | x<M hm k a}⊆⋃ w∈words m k, {a | x<birth a w} := by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨latest hm k a,Set.mem_iUnion.mpr ⟨mem_words.mpr (latest_len hm k a),ha⟩⟩
  apply (measureReal_mono H (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    (∑ w∈words m k, μ.real {a | x<birth a w})
      ≤ ∑ w∈words m k, (phi m θ)^k*Real.exp (-(θ*x)) := by
        apply Finset.sum_le_sum
        intro w hw
        simpa [mem_words.mp hw] using path_tail facts w hθ hθ1 x
    _ = ((m:ℝ)*phi m θ)^k*Real.exp (-(θ*x)) := by
      rw [Finset.sum_const, nsmul_eq_mul,words_card,Nat.cast_pow,mul_pow]
      ring
lemma M_tail_rate {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (hm : 2≤m) (k : ℕ) {θ : ℝ} (hθ : 0<θ) (hθ1 : θ<1) (y : ℝ) :
    μ.real {a | rate m θ*(k:ℝ)+y<M (show 0<m by omega) k a}≤Real.exp (-(θ*y)) := by
  apply (M_tail facts (show 0<m by omega) k hθ hθ1 _).trans_eq
  rw [←rate_exp hm hθ hθ1,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  ring

lemma mean_block_exists {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (hm : 0<m) {v : ℝ} (sat : SaturationLaw hm μ v)
    {c : ℝ} (hc : 0<c) (hcv : c<v) :
    ∃ r : ℕ, 0<r ∧ c*(r:ℝ)<∫ a,M hm r a ∂μ := by
  let b := (c+v)/2
  have hb : 0<b := by dsimp [b]; linarith
  have hbv : b<v := by dsimp [b]; linarith
  have hcb : c<b := by dsimp [b]; linarith
  have hratio : c/b<1 := (div_lt_iff₀ hb).2 (by simpa using hcb)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((sat b hb hbv).eventually (Ioi_mem_nhds hratio))
  let r := max K 1
  have hr : 0<r := by dsimp [r]; omega
  refine ⟨r,hr,?_⟩
  have hprob := hK r (le_max_left ..)
  let S := {a : Sample m | b*(r:ℝ)≤M hm r a}
  have hS : MeasurableSet S := measurableSet_le measurable_const (M_meas hm r)
  have H := event_integral_lower (M_integrable facts hm r) hS (b:=b*(r:ℝ))
    (M_nonneg hm r) (fun a ha => ha)
  change c/b<μ.real S at hprob
  have H' : c<b*μ.real S := by rw [mul_comm b]; exact (div_lt_iff₀ hb).mp hprob
  apply lt_of_lt_of_le _ H
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  nlinarith only [mul_lt_mul_of_pos_right H' hr']

lemma root_survival {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) {t : ℝ} (ht : 0≤t) :
    Real.exp (-((m:ℝ)*t))≤μ.real {a : Sample m | ∀ i : Fin m, t<(a [] i : ℝ)} := by
  obtain ⟨ν,hν,hS,h⟩ := facts.root_conditional
  letI : IsProbabilityMeasure ν := hν
  rw [h t ht]
  let g : ℝ→ℝ := fun s => Real.exp (-((m:ℝ)*max (t-s) 0))
  have hg : Measurable g := by unfold g; fun_prop
  have hg1 (s : ℝ) : g s≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hg0 (s : ℝ) : 0≤g s := (Real.exp_pos _).le
  have hint : Integrable g ν := (integrable_const (1:ℝ)).mono_nonneg hg.aestronglyMeasurable
    (Eventually.of_forall hg0) (Eventually.of_forall hg1)
  calc
    Real.exp (-((m:ℝ)*t)) = ∫ s, Real.exp (-((m:ℝ)*t)) ∂ν := by simp
    _ ≤ ∫ s, g s ∂ν := by
      apply integral_mono_ae (integrable_const _) hint
      filter_upwards [hS] with s hs
      have hh : max (t-s) 0≤t := max_le (by linarith) ht
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_left hh (by positivity))
end HJ
