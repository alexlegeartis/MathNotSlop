import Mathlib.Analysis.Calculus.Deriv.Pow
import Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
namespace Sakata
open Set Real MeasureTheory
noncomputable section
def L (σ s : ℝ) : ℝ := ∫ t in Icc (0:ℝ) 1, p t * G σ (s-t)
def H : ℝ → ℝ := G (1/4)
def U (x : ℝ) := ∫ t in (0:ℝ)..x, H t
def J (s : ℝ) := U s - U (s-1)
lemma hcH : Continuous H := by unfold H G; fun_prop
lemma hU (x : ℝ) : HasDerivAt U (H x) x :=
  intervalIntegral.integral_hasDerivAt_right (hcH.intervalIntegrable _ _)
    (hcH.stronglyMeasurableAtFilter _ _) hcH.continuousAt
lemma hH (x : ℝ) : HasDerivAt H (-16*x*H x) x := by
  unfold H G
  convert! (((hasDerivAt_id' x).pow 2).neg.div_const (2*(1/4:ℝ)^2)).exp using 1 <;> try rfl
  all_goals simp <;> ring
def ant (s t : ℝ) := -(p s-1/64)*U (s-t)-(1-(s+t)/4)/16*H (s-t)
lemma hant (s t : ℝ) : HasDerivAt (ant s) (p t * H (s-t)) t := by
  have d := (hasDerivAt_id' t).const_sub s
  unfold ant
  convert! (((hU (s-t)).comp t d).const_mul (-(p s-1/64))).sub
    ((((((hasDerivAt_id' t).const_add s).div_const 4).const_sub 1).div_const 16).mul
    ((hH (s-t)).comp t d)) using 1 <;> try rfl
  all_goals simp [Function.comp_def,p,f] <;> ring
lemma Lform (s : ℝ) :
    L (1/4) s = (p s-1/64)*J s + (1-s/4)/16*H s - (1-(s+1)/4)/16*H (s-1) := by
  have hc : Continuous (fun t => p t * H (s-t)) := by unfold p f H G; fun_prop
  change (∫ t in Icc (0:ℝ) 1, p t * H (s-t)) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hant s t) (hc.intervalIntegrable _ _)]
  simp only [ant,J,sub_zero,add_zero]
  ring
def L1 (s : ℝ) := (1-s/2)*J s + (H (s-1)-H s)/32-3/4*H (s-1)
def L2 (s : ℝ) := -J s/2+H s+(12*(s-1)-1/2)*H (s-1)
lemma dJ (s : ℝ) : HasDerivAt J (H s - H (s-1)) s := by
  unfold J
  simpa using! (hU s).sub ((hU (s-1)).comp s ((hasDerivAt_id' s).sub_const 1))
lemma dL (s : ℝ) : HasDerivAt (L (1/4)) (L1 s) s := by
  rw [show L (1/4) = _ from funext Lform]
  have i := hasDerivAt_id' s
  have b := (i.div_const 4).const_sub 1
  convert! ((((i.mul b).sub_const (1/64)).mul (dJ s)).add ((b.div_const 16).mul (hH s))).sub
    (((((i.add_const 1).div_const 4).const_sub 1).div_const 16).mul
     ((hH (s-1)).comp s (i.sub_const 1))) using 1 <;> try rfl
  all_goals simp [Function.comp_def,L1,p,f] <;> ring
lemma dL1 (s : ℝ) : HasDerivAt L1 (L2 s) s := by
  have i := hasDerivAt_id' s
  have e := (hH (s-1)).comp s (i.sub_const 1)
  unfold L1
  convert! ((((i.div_const 2).const_sub 1).mul (dJ s)).add
    ((e.sub (hH s)).div_const 32)).sub (e.const_mul (3/4)) using 1 <;> try rfl
  all_goals
    simp [Function.comp_def,L2] <;> ring
end
end Sakata
