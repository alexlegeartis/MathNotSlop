import LiteralLimits
import Mathlib.MeasureTheory.Group.Integral
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace BM
structure SmoothUnit where
  g : ℝ→ℝ
  smooth : ContDiff ℝ ⊤ g
  supp : ∃ R : ℝ, ∀ x, R < |x| → g x=0
  l2i : Integrable (fun x => (g x)^2) volume
  enti : Integrable (entropy g) volume
  deri : Integrable (fun x => (deriv g x)^2) volume
  norm_one : (∫ x, (g x)^2)=1

-- The classical ground-state substitution before the logarithmic Sobolev
-- inequality, with an arbitrary smooth compactly supported test g.
-- In particular, it does not assume any estimate at the translating centre.
structure GroundBackground where
  ent_integrable : ∀ f : WeightedUnit, Integrable (fun x => weight x*entropy f.f x) volume
  upper : ∀ t : ℝ, 0<t → BddAbove (Set.range (potential t)) →
    ∀ f : WeightedUnit, score t f ≤ sSup (Set.range (potential t)) -
      (1/2:ℝ)*Real.log (Real.pi*Real.exp 2*t)
  bump : CompactUnit
  transform : ∀ g : SmoothUnit, ∃ f : WeightedUnit,
    f.f=(fun x => Real.exp (U x/2)*g.g x) ∧ f.d=deriv (fun x => Real.exp (U x/2)*g.g x) ∧
    ∀ t : ℝ, Integrable (fun x => potential t x*(g.g x)^2) volume ∧
       score t f=(∫ x, entropy g.g x)-t*(∫ x, (deriv g.g x)^2)+
          ∫ x, potential t x*(g.g x)^2

def shiftFun (h : CompactUnit) (c x : ℝ) : ℝ := h.h (x-c)
theorem shift_deriv (h : CompactUnit) (c x : ℝ) :
    deriv (shiftFun h c) x=deriv h.h (x-c) := by
  have hd := (h.smooth.differentiable (by simp) (x-c)).hasDerivAt
  have hx : HasDerivAt (fun x : ℝ => x-c) 1 x := (hasDerivAt_id x).sub_const c
  unfold shiftFun
  have he := (hd.comp x hx).deriv
  change deriv (fun z => h.h (z-c)) x=deriv h.h (x-c)*1 at he
  rw [mul_one] at he
  exact he
theorem shift_supp (h : CompactUnit) (c : ℝ) : ∀ x, |c|+1 < |x| → shiftFun h c x=0 := by
  intro x hx
  unfold shiftFun
  apply h.supp
  have ht := abs_add_le (x-c) c
  rw [sub_add_cancel] at ht
  linarith

def shiftSmooth (h : CompactUnit) (c : ℝ) : SmoothUnit where
  g := shiftFun h c
  smooth := by unfold shiftFun; exact h.smooth.comp (contDiff_id.sub contDiff_const)
  supp := ⟨|c|+1,shift_supp h c⟩
  l2i := by simpa [shiftFun,sub_eq_add_neg] using h.l2i.comp_add_right (-c)
  enti := by
    change Integrable (fun x => entropy h.h (x-c)) volume
    simpa only [sub_eq_add_neg] using h.ent_i.comp_add_right (-c)
  deri := by simp_rw [shift_deriv,sub_eq_add_neg]; exact h.der_i.comp_add_right (-c)
  norm_one := by
    unfold shiftFun
    exact (integral_sub_right_eq_self (μ := volume) (fun x : ℝ => (h.h x)^2) c).trans h.norm_one

theorem shift_entropy_integral (h : CompactUnit) (c : ℝ) :
    (∫ x, entropy (shiftFun h c) x)=ent0 h := by
  unfold entropy shiftFun ent0
  exact integral_sub_right_eq_self (fun x => (h.h x)^2*Real.log ((h.h x)^2)) c

theorem shift_energy_integral (h : CompactUnit) (c : ℝ) :
    (∫ x, (deriv (shiftFun h c) x)^2)=kin0 h := by
  simp_rw [shift_deriv]
  unfold kin0
  exact integral_sub_right_eq_self (fun x => (deriv h.h x)^2) c

theorem derive_translation (B : GroundBackground) (h : CompactUnit) (c : ℝ) :
    ∃ f : WeightedUnit, f.f=translated h c ∧ f.d=deriv (translated h c) ∧
      ∀ t : ℝ, Integrable (fun z => potential t (c+z)*(h.h z)^2) volume ∧
        score t f=ent0 h-t*kin0 h+∫ z, potential t (c+z)*(h.h z)^2 := by
  obtain ⟨f,hf,hd,hscore⟩ := B.transform (shiftSmooth h c)
  refine ⟨f,hf,hd,?_⟩
  intro t
  obtain ⟨hi,he⟩ := hscore t
  change Integrable (fun x => potential t x*(shiftFun h c x)^2) volume at hi
  change score t f=(∫ x, entropy (shiftFun h c) x)-t*(∫ x, (deriv (shiftFun h c) x)^2)+
    ∫ x, potential t x*(shiftFun h c x)^2 at he
  have hI : (fun z => potential t (z+c)*(shiftFun h c (z+c))^2)=(fun z => potential t (c+z)*(h.h z)^2) := by
    funext z; simp [shiftFun,add_comm]
  have hi' := hi.comp_add_right c
  change Integrable (fun z => potential t (z+c)*(shiftFun h c (z+c))^2) volume at hi'
  rw [hI] at hi'
  have hj := integral_add_right_eq_self (μ := volume) (fun x => potential t x*(shiftFun h c x)^2) c
  change (∫ z, potential t (z+c)*(shiftFun h c (z+c))^2)=(∫ x, potential t x*(shiftFun h c x)^2) at hj
  rw [hI] at hj
  rw [shift_entropy_integral,shift_energy_integral,←hj] at he
  exact ⟨hi',he⟩

def deriveGroundFacts (B : GroundBackground) : GroundStateFacts :=
  ⟨B.ent_integrable,B.upper,B.bump,derive_translation B⟩

theorem H0_asymptotic_background (B : GroundBackground) :
    Tendsto (fun t : ℝ => H0 t/Real.exp (1/t-3)) (𝓝[>]0) (𝓝 1) :=
  H0_small_time (deriveGroundFacts B)

structure FinalBackground where
  diag : ∀ w rates : ℕ→ℝ, (∀ i, 0<w i) → (∀ i, 0≤rates i) → Nonempty (DiagonalConstruction w rates)
  coins : CoinFacts
  refreshAll : ∀ rates : ℕ→ℝ, (∀ i, 0<rates i) → Nonempty (RefreshConstruction coins rates)
  ground : GroundBackground

def finalInputs (K : FinalBackground) : GeneralConstructionFacts :=
  ⟨K.diag,K.coins,K.refreshAll,deriveGroundFacts K.ground⟩

theorem final_question_iii (K : FinalBackground) (γ : ℝ) (hγ : 0<γ) :
    ∃ M : FormModel ℕ, Ultracontractive M ∧ SharpNash γ⁻¹ (modelNash M) ∧ SharpDoubleOrder γ (modelHeat M) :=
  full_literal_iii (finalInputs K) γ hγ

theorem final_question_iv (K : FinalBackground) (γ : ℝ) (hγ : 0<γ) (hγ' : γ<1) :
    ∃ M : FormModel Omega, Ultracontractive M ∧ ModelConservative M ∧
      SharpNash γ⁻¹ (modelNash M) ∧ SharpDoubleOrder (γ/(1-γ)) (modelHeat M) :=
  full_literal_iv (finalInputs K) γ hγ hγ'

theorem final_question_v (K : FinalBackground) (γ : ℝ) (hγ : 0<γ) :
    ∃ M : FormModel Omega, Ultracontractive M ∧ ModelConservative M ∧
      SharpNash (1+γ⁻¹) (modelNash M) ∧ SharpDoubleOrder γ (modelHeat M) :=
  full_literal_v (finalInputs K) γ hγ

theorem final_question_H0 (K : FinalBackground) :
    Tendsto (fun t : ℝ => H0 t/Real.exp (1/t-3)) (𝓝[>]0) (𝓝 1) :=
  H0_asymptotic_background K.ground

end BM

