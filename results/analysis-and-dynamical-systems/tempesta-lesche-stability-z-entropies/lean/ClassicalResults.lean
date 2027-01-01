import Limits
import ExampleCriteria

namespace ZE
open Set Filter
open scoped BigOperators Topology

/-- Literal normalized entropy and uniform maximum, finite nondegenerate
    simplex dimensions; no external theorem hypotheses. -/
theorem normalization (G:GroupLog) {α:ℝ} (ha0:0<α) (ha:α≠1) {W:ℕ} (hW:2≤W)
    (p q:Prob W) :
    0<Zmax G α W ∧
    Z G α (uniform W (by omega))=Zmax G α W ∧
    (0≤Z G α p ∧ Z G α p≤Zmax G α W) ∧
    chg G α p q=|Z G α p-Z G α q|/Zmax G α W:=
  ⟨Zmax_pos G hW ha,uniform_Zmax G α W (by omega),Z_bounds G hW ha0 ha p,
    chg_eq_Z G ha p q (Zmax_pos G hW ha)⟩

theorem low_full (G:GroupLog) {α:ℝ} (ha0:0<α) (ha1:α<1) :
    (Stable G α ↔ ∃ A:ℝ,1<A ∧ 1<liminf (ratio G A) atTop) ∧
    (Stable G α ↔ 0<liminf (derivativeRatio G) atTop) ∧
    (Stable G α → ∃ C b:ℝ,0<C ∧ 0<b ∧ ∀ t:ℝ,0≤t → t≤1 → omega G α t≤C*t^b) ∧
    (¬Stable G α → FullRange G α) ∧
    (∃ B:ℝ,0<B ∧ ∀ t:ℝ,0<t → t≤smallT α →
      R G (t^α)≤B*omega G α t ∧ omega G α t≤gridConst α*R G (t^α)):=by
  refine ⟨(low_stability G ha0 ha1).trans (dilation_liminf G),
    (low_stability G ha0 ha1).trans ((derivative_iff_dilation G).symm.trans (derivative_liminf G)),
    fun H=>dilation_power_modulus G ha0 ha1 ((low_stability G ha0 ha1).mp H),?_ ,
    low_modulus_comparison G ha0 ha1⟩
  intro H
  exact low_failure_full G ha0 ha1 (fun D=>H ((low_stability G ha0 ha1).mpr D))

theorem high_full (G:GroupLog) {α:ℝ} (ha:1<α) :
    (Stable G α ↔ FiniteEndpoint G) ∧
    (FiniteEndpoint G → Tendsto G.L (𝓝[>] (0:ℝ)) (𝓝 (lower G))) ∧
    (¬FiniteEndpoint G → Tendsto G.L (𝓝[>] (0:ℝ)) atBot) ∧
    (¬Stable G α → FullRange G α) ∧
    (FiniteEndpoint G → ∀ t:ℝ,0≤t →
      Fmod G α t/|lower G|≤omega G α t ∧ omega G α t≤Fmod G α t/|G.L (uniformPower α 2)|):=by
  refine ⟨high_stability G ha,lower_tendsto G,lower_tendsto_atBot G,?_ ,
    fun B t ht=>high_mod_comparison G B ha ht⟩
  intro H
  exact high_failure_full G ha (fun B=>H ((high_stability G ha).mpr B))

/-- The non-trace-form Sharma–Mittal subfamily in Eq.(12) of
    Aktürk–Bağcı–Sever: r=1-κ(1-α), 0<κ<1. This is simply the checked
    power-log example in the alternate parameterization. -/
theorem sharma_mittal_formula {κ α r:ℝ} (hk0:0<κ) (hk1:κ<1) (ha:α≠1)
    (hr:r=1-κ*(1-α)) {W:ℕ} (p:Prob W) :
    Z (powerLog κ hk0 hk1) α p=((power α p)^((1-r)/(1-α))-1)/(1-r):=by
  subst r
  have E:(1-(1-κ*(1-α)))/(1-α)=κ:=by
    field_simp [show 1-α≠0 by exact sub_ne_zero.mpr ha.symm] <;> ring
  rw [E]
  unfold Z powerLog
  simp only
  rw [div_div]
  congr 1
  ring

#print axioms normalization
#print axioms stable_iff_modulus_limit
#print axioms low_full
#print axioms high_full
#print axioms pure_Zzero
#print axioms log_classification
#print axioms power_classification
#print axioms kani_classification
#print axioms sharma_mittal_formula
end ZE
