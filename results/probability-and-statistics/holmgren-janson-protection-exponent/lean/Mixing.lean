import Renewal
import Boot
open MeasureTheory Set Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace HJ
def expo (t : ℝ) : ℝ := Real.exp (-t)
lemma expo_meas : Measurable expo := by unfold expo; fun_prop
lemma expo_integrable (c : ℝ) : IntegrableOn expo (Ici c) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_neg_Ioi c)
lemma expo_mass (c : ℝ) : (∫ t in Ici c, expo t) = expo c := by
  rw [integral_Ici_eq_integral_Ioi]; exact integral_exp_neg_Ioi c
lemma expo_density : Density expo := by
  refine ⟨expo_meas,fun t ht => (Real.exp_pos _).le,fun t ht => ?_,expo_integrable 0,?_⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  · rw [expo_mass]; simp [expo]

def lap (g : ℝ→ℝ) : ℝ := ∫ t in Ici (0:ℝ), expo t*g t
def P {m} (μ : Measure (Sample m)) (k : ℕ) : ℝ := lap (q μ k)

-- HJ internal-root stopping law (§7.2, Theorem 5.14), the
-- initial Exp(1) convolution with the empty root, and (10.11).
-- These are known distributional identities, not protection estimates.
structure SourceMix {m} (μ : Measure (Sample m)) (f : ℝ→ℝ) (h : ℕ→ℝ→ℝ) : Prop where
  recursion : Recurrence m f h
  initial : ∀ t≥0, h 0 t=1-Real.exp (-t)
  hconv : ∀ j t, 0≤t → h j t=conv expo (q μ j) t
  pmix : ∀ j, P μ j=2*lap (h j)

lemma hband_from_q {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ] {f h}
    (mix : SourceMix μ f h) {c β : ℝ} (hβ : 0≤β) (H : Band (q μ) c β) :
    Band h c β := by
  obtain ⟨K,hK⟩ := H
  refine ⟨K,fun k hk t ht htk => ?_⟩
  rw [mix.hconv k t ht]
  apply conv_le expo_density (q_meas μ k) hβ
  intro u hu hut
  exact ⟨q_nonneg μ k u,hK k hk u hu (hut.trans htk)⟩

theorem early_super {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (rn : RenewalInput μ) (hm : 0<m) {f h}
    (mix : SourceMix μ f h) {v c : ℝ} (sat : SaturationLaw hm μ v) (hc : 0<c) (hcv : c<v) :
    EarlySuper h c := by
  let c1 := (2*c+v)/3
  let c2 := (c+2*v)/3
  have hc1 : c<c1 := by dsimp [c1]; linarith
  have hc2 : c1<c2 := by dsimp [c1,c2]; linarith
  have hc2v : c2<v := by dsimp [c2]; linarith
  obtain ⟨β,hβ,hβ1,H⟩ := uniform_gap facts rn hm sat (show 0<c2 by linarith) hc2v
  have H' := hband_from_q mix hβ H
  exact mix.recursion.zero_to_super hc hc1 (mix.recursion.band_to_zero (by linarith) hc2 hβ hβ1 H')

lemma lap_integrable {g : ℝ→ℝ} (hg : Measurable g)
    (h : ∀ t≥0, 0≤g t ∧ g t≤1) :
    IntegrableOn (fun t => expo t*g t) (Ici 0) := by
  apply (expo_integrable 0).mono_nonneg (expo_meas.mul hg).aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_Ici).2
    exact Eventually.of_forall fun t ht => mul_nonneg (Real.exp_pos _).le (h t ht).1
  · apply (ae_restrict_iff' measurableSet_Ici).2
    refine Eventually.of_forall fun t ht => ?_
    simpa [expo] using mul_le_mul_of_nonneg_left (h t ht).2 (Real.exp_pos _).le

lemma expo_nonneg (t : ℝ) : 0≤expo t := (Real.exp_pos _).le

lemma lap_upper {g : ℝ→ℝ} (hg : Measurable g)
    (h : ∀ t≥0, 0≤g t ∧ g t≤1) {A ε : ℝ} (hA : 0≤A) (hε : 0≤ε)
    (H : ∀ t, 0≤t → t≤A → g t≤ε) :
    lap g≤ε+expo A := by
  let l := Icc (0:ℝ) A
  let r := Ioi A
  have hl : l⊆Ici 0 := fun _ h => h.1
  have hr : r⊆Ici 0 := fun _ h => hA.trans h.le
  have hdis : Disjoint l r := Set.disjoint_left.mpr (fun x hx hx' => not_lt_of_ge hx.2 hx')
  have hunion : l∪r=Set.Ici 0 := by
    ext x; change ((0≤x ∧ x≤A) ∨ A<x) ↔ 0≤x
    constructor
    · rintro (⟨hx,_⟩|hx); exact hx; linarith
    · intro hx; by_cases h : x≤A; exact Or.inl ⟨hx,h⟩; exact Or.inr (lt_of_not_ge h)
  have hI := lap_integrable hg h
  unfold lap
  rw [←hunion,setIntegral_union hdis measurableSet_Ioi (hI.mono_set hl) (hI.mono_set hr)]
  have Hb : (∫ t in l, expo t*g t)≤ε := by
    calc
      (∫ t in l, expo t*g t)≤∫ t in l, expo t*ε := by
        apply setIntegral_mono_on (hI.mono_set hl) ((expo_integrable 0).mono_set hl |>.mul_const ε) measurableSet_Icc
        intro t ht
        exact mul_le_mul_of_nonneg_left (H t ht.1 ht.2) (expo_nonneg t)
      _ = (∫ t in l, expo t)*ε := integral_mul_const _ _
      _ ≤ 1*ε := by
        apply mul_le_mul_of_nonneg_right _ hε
        rw [←expo_density.mass]
        exact setIntegral_mono_set (expo_integrable 0)
          (Eventually.of_forall expo_nonneg) (Eventually.of_forall hl)
      _ = ε := one_mul _
  have Ht : (∫ t in r, expo t*g t)≤expo A := by
    calc
      (∫ t in r, expo t*g t)≤∫ t in r, expo t := by
        apply setIntegral_mono_on (hI.mono_set hr) (integrableOn_exp_neg_Ioi A) measurableSet_Ioi
        intro t ht
        have H' := (h t (hr ht)).2
        simpa [expo] using mul_le_mul_of_nonneg_left H' (expo_nonneg t)
      _ = expo A := integral_exp_neg_Ioi A
  linarith

theorem P_upper {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ] {f h}
    (mix : SourceMix μ f h) {c : ℝ} (hc : 0<c) (H : EarlySuper h c) :
    ∃ K : ℕ, ∀ k≥K, P μ k≤4*Real.exp (-(c*(k:ℝ))) := by
  obtain ⟨K,hK⟩ := H c hc
  refine ⟨K,fun k hk => ?_⟩
  have hA : 0≤c*(k:ℝ) := by positivity
  have H' := lap_upper (mix.recursion.measurable k)
    (fun t ht => ⟨mix.recursion.nonneg k t ht,mix.recursion.le_one k ht⟩)
    (A:=c*(k:ℝ)) (ε:=Real.exp (-(c*(k:ℝ)))) hA (by positivity) (hK k hk)
  rw [mix.pmix]
  dsimp [expo] at H'
  linarith
end HJ
