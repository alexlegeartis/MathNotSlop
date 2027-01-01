import Integral
import MeanProps
import Growth

namespace HardyDev
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Precisely the relevant implication of Páles–Pasteczka (2018),
Theorem 3.4, arXiv:1710.02060v2 p.9. Required hypotheses:
strictly increasing continuous concave generator on (0,∞), normalized
at 1 (the Generator structure); genuine integrability, positive null
integral endpoint. The published theorem gives the least Hardy constant
for its uniquely defined homogeneous deviation mean; our mean is that
root by Base.mean_spec and root_unique. No new axiom. -/
def HardyCriterion:Prop:=
  ∀g:Generator,ConcaveOn ℝ (Ioi 0) g.f→
    IntervalIntegrable (fun t:ℝ=>g.f (1/t)) volume 0 1→
    ∀H:ℝ,0<H→IntervalIntegrable (fun t:ℝ=>g.f (1/t)) volume 0 H→
      (∫ t in (0:ℝ)..H,g.f (1/t))=0→HardyConstant (mean g) H

/-- The classical Hardy/Landau/Carleman/Knopp theorem for power means,
with the exact positive summable sequence model. This is the known
sufficient direction already cited in Páles–Persson (2004), p.522–523,
Theorem A, and Páles–Pasteczka (2018) Introduction formula (1). -/
def ClassicalPowerHardy:Prop:=
  ∀p:ℝ,p<1→∃D:ℝ,0<D ∧ HardyBound (fun n x=>powerMean p x) D

theorem prescribed_hardy (prior:HardyCriterion){H:ℝ}(hH:1<H):
    HardyConstant (mean (gen (parameter H) (parameter_pos hH))) H:=by
  let g:=gen (parameter H) (parameter_pos hH)
  have I:=prescribed_integral hH
  exact prior g (gen_concave _ _) I.1 H (zero_lt_one.trans hH) I.2.1 I.2.2

/-- Retains the classical affirmative sufficiency direction of the
2004 question, separately from the refutation of necessity. -/
theorem power_bound_suffices (prior:ClassicalPowerHardy)(M:Mean)
    (nonneg:∀n x,Positive x→0≤M n x){p C:ℝ}(hp:p<1)(hC:0<C)
    (h:∀n x,Positive x→M n x≤C*powerMean p x):∃H:ℝ,0<H ∧ HardyBound M H:=by
  obtain ⟨D,hD,H⟩:=prior p hp
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro x hx hs
  have B:=H x hx hs
  have V:∀n,Positive (initialVector x n):=fun n i=>hx i.val
  have L:∀n,M n (initialVector x n)≤C*powerMean p (initialVector x n):=
    fun n=>h n (initialVector x n) (V n)
  have N:∀n,0≤M n (initialVector x n):=fun n=>nonneg n _ (V n)
  have S:Summable (fun n=>C*powerMean p (initialVector x n)):=B.1.mul_left C
  have MS:=Summable.of_nonneg_of_le N L S
  refine ⟨MS,?_⟩
  calc
    _≤∑'n,C*powerMean p (initialVector x n):=MS.tsum_le_tsum L S
    _=C*(∑'n,powerMean p (initialVector x n)):=B.1.tsum_mul_left C
    _≤C*(D*(∑'n,x n)):=mul_le_mul_of_nonneg_left B.2 hC.le
    _=_:=by ring

theorem domination_suffices (prior:ClassicalPowerHardy)(g:Generator){p:ℝ}
    (hp:p<1)(hd:Domination g p):∃H:ℝ,0<H ∧ HardyBound (mean g) H:=by
  obtain ⟨C,hC,h⟩:=hd
  exact power_bound_suffices prior (mean g) (fun _ x hx=>(mean_spec g x hx).1.le) hp hC h

end
end HardyDev
