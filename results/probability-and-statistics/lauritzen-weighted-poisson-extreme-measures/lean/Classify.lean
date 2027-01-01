import FiniteLaw
import Mathlib.MeasureTheory.Measure.Dirac

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal Topology
namespace Lauritzen

-- The existence of the actual independent countable product Poisson laws is
-- part of the original model (Lauritzen 1980 p.9), and classical countable
-- product probability measure existence. No classification is assumed.
def ProductExistencePrior : Prop := ∀ θ:ℝ,0<θ → ∃ P:Law,ProductAt θ P

def productLaw (exist:ProductExistencePrior) (θ:ℝ) (hθ:0<θ) : Law :=
  Classical.choose (exist θ hθ)
lemma productLaw_spec (exist:ProductExistencePrior) (θ:ℝ) (hθ:0<θ) :
    ProductAt θ (productLaw exist θ hθ) := Classical.choose_spec (exist θ hθ)
def finiteLaw (exist:ProductExistencePrior) (y:ℕ) : Law :=
  conditioned (productLaw exist (1/2) (by norm_num)) (totalExact y)
lemma finiteLaw_spec (exist:ProductExistencePrior) (y:ℕ) : FiniteAt y (finiteLaw exist y) :=
  finite_conditioned (by norm_num) (by norm_num) (productLaw_spec exist _ _) y
lemma totalExact_zero : totalExact 0 = {(fun _:ℕ=>0)} := by
  ext ω; simp only [totalExact,mem_iInter,mem_singleton_iff,totalEvent,mem_setOf_eq,zero_add]
  constructor
  · intro H; funext i
    have H' := H i
    rw [show 1+i=i+1 by omega,total_step] at H'
    have he : (i+1)*ω i=0:=by omega
    exact (Nat.mul_eq_zero.mp he).resolve_left (by omega)
  · intro H; subst ω; intro i; simp [total]
lemma finiteLaw_zero (exist:ProductExistencePrior) : finiteLaw exist 0=Measure.dirac (fun _:ℕ=>0) := by
  let P:=productLaw exist (1/2) (by norm_num)
  have hp := productLaw_spec exist (1/2) (by norm_num)
  letI : IsProbabilityMeasure P:=⟨hp.1⟩
  have hpos := totalExact_pos (by norm_num : (0:ℝ)<1/2) (by norm_num) hp 0
  change 0<P.real (totalExact 0) at hpos
  have hne : P {(fun _:ℕ=>0)}≠0:=by
    intro H; rw [totalExact_zero] at hpos; simp [measureReal_def,H] at hpos
  change conditioned P (totalExact 0)=_
  rw [totalExact_zero,conditioned,Measure.restrict_singleton,smul_smul,ENNReal.inv_mul_cancel hne (measure_ne_top P _),one_smul]

-- Existence and uniqueness of both families are now explicit on the actual
-- product measurable space; the earlier list-extremality theorem is separate.
theorem complete_classification (exist:ProductExistencePrior) (boundary:BoundaryPrior)
    (listed:ListedPrior) (inv:ProductInversionPrior) (gauss:GaussianTransformPrior) (P:Law) :
    Extreme P ↔ (∃ (θ:ℝ) (hθ:1≤θ),P=productLaw exist θ (by linarith)) ∨
      ∃ y:ℕ,P=finiteLaw exist y := by
  rw [extreme_classification boundary listed inv gauss]
  constructor
  · rintro (⟨θ,hθ,hP⟩|⟨y,hP⟩)
    · left
      have hp:=productLaw_spec exist θ (by linarith : 0<θ)
      exact ⟨θ,hθ,prefix_unique P _ hP.1 hp.1 (fun x=>(hP.2 x).trans (hp.2 x).symm)⟩
    · right
      have hp:=finiteLaw_spec exist y
      exact ⟨y,prefix_unique P _ hP.1 hp.1 (fun x=>(hP.2 x).trans (hp.2 x).symm)⟩
  · rintro (⟨θ,hθ,rfl⟩|⟨y,rfl⟩)
    · left; exact ⟨θ,hθ,productLaw_spec exist _ _⟩
    · right; exact ⟨y,finiteLaw_spec exist y⟩
lemma any_subcritical_parameter (exist:ProductExistencePrior) (θ:ℝ) (hθ:0<θ) (hθ1:θ<1) (y:ℕ) :
    conditioned (productLaw exist θ hθ) (totalExact y)=finiteLaw exist y :=
  finite_conditional_independence hθ hθ1 (by norm_num) (by norm_num)
    (productLaw_spec exist θ hθ) (productLaw_spec exist _ _) y
end Lauritzen
