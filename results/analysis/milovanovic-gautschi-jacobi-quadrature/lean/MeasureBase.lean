import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace JacobiQuad
noncomputable section

def vol01 : Measure ℝ := volume.restrict (Ioo 0 1)
def h (x : ℝ) : ℝ := x*(1-x)
def dens (A B x : ℝ) : ℝ := x^(A-1)*(1-x)^(B-1)
def mu (A B : ℝ) : Measure ℝ := vol01.withDensity (fun x => ENNReal.ofReal (dens A B x))
def mass (A B : ℝ) : ℝ := ∫ _x : ℝ, (1:ℝ) ∂mu A B
lemma h_pos {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : 0<h x := mul_pos hx.1 (sub_pos.mpr hx.2)
lemma dens_pos (A B : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : 0<dens A B x :=
  mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
lemma dens_meas (A B : ℝ) : Measurable (dens A B) := by unfold dens; fun_prop
lemma h_meas : Measurable h := by unfold h; fun_prop
lemma mu_ac (A B : ℝ) : mu A B ≪ volume := by
  exact (withDensity_absolutelyContinuous _ _).trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
lemma mu_ae (A B : ℝ) : ∀ᵐ x ∂mu A B, x∈Ioo (0:ℝ) 1 := by
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

/-- Classical Euler beta integral inputs. The density and moments are actual unnormalised
volume integrals on (0,1); positivity and finiteness apply only for A,B>0. -/
structure BetaFacts : Prop where
  integrable_density : ∀ A B : ℝ, 0<A → 0<B → Integrable (dens A B) vol01
  pos_mass : ∀ A B : ℝ, 0<A → 0<B → 0<mass A B
  first : ∀ A B : ℝ, 0<A → 0<B →
    (∫ x, x ∂mu A B)= A/(A+B)*mass A B
  second : ∀ A B : ℝ, 0<A → 0<B →
    (∫ x, x^2 ∂mu A B)= A*(A+1)/((A+B)*(A+B+1))*mass A B

lemma betaFinite (D : BetaFacts) {A B : ℝ} (ha : 0<A) (hb : 0<B) : IsFiniteMeasure (mu A B) := by
  constructor
  unfold mu
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt ((D.integrable_density A B ha hb).hasFiniteIntegral)

lemma mu_ne_zero (D : BetaFacts) {A B : ℝ} (ha : 0<A) (hb : 0<B) : mu A B ≠ 0 := by
  intro H
  have hh := D.pos_mass A B ha hb
  unfold mass at hh
  rw [H,integral_zero_measure] at hh
  exact (lt_irrefl _ hh)
lemma dens_shift {A B x : ℝ} (d : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    dens (A+d) (B+d) x=dens A B x*(h x)^d := by
  unfold dens h
  have h1 : 0<1-x := sub_pos.mpr hx.2
  rw [show A+d-1=A-1+d by ring, show B+d-1=B-1+d by ring,
      Real.rpow_add hx.1,Real.rpow_add h1,Real.mul_rpow hx.1.le h1.le]
  ring
lemma measure_shift (A B d : ℝ) :
    mu (A+d) (B+d) = (mu A B).withDensity (fun x => ENNReal.ofReal ((h x)^d)) := by
  unfold mu
  rw [← withDensity_mul vol01 (dens_meas A B).ennreal_ofReal ((h_meas.pow_const d).ennreal_ofReal)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)] with x hx
  change ENNReal.ofReal (dens (A+d) (B+d) x)=ENNReal.ofReal (dens A B x)*ENNReal.ofReal ((h x)^d)
  rw [dens_shift d hx,ENNReal.ofReal_mul (dens_pos A B hx).le]

lemma shift_integral (A B d : ℝ) (f : ℝ→ℝ) :
    (∫ x, f x ∂mu (A+d) (B+d)) = ∫ x, f x*(h x)^d ∂mu A B := by
  rw [measure_shift,integral_withDensity_eq_integral_toReal_smul ((h_meas.pow_const d).ennreal_ofReal) (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [mu_ae A B] with x hx
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (h_pos hx).le _),smul_eq_mul,mul_comm]
lemma shift_integrable (A B d : ℝ) (f : ℝ→ℝ) :
    Integrable f (mu (A+d) (B+d)) ↔ Integrable (fun x => f x*(h x)^d) (mu A B) := by
  rw [measure_shift,integrable_withDensity_iff ((h_meas.pow_const d).ennreal_ofReal)
    (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [mu_ae A B] with x hx
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (h_pos hx).le _)]
end
end JacobiQuad
