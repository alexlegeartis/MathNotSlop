import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory Topology
noncomputable section
namespace QiScalar
def av (w g : ℝ → ℝ) (r s : ℝ) := ∫ v in (0:ℝ)..1, w v * g ((1-v)*r+v*s)
lemma dav {w g h : ℝ → ℝ} (hw : Continuous w) (hh : Continuous h)
    (hg : ∀ x, HasDerivAt g (h x) x) (r s : ℝ) :
    HasDerivAt (av w g r) (av (fun v => w v*v) h r s) s := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  let F := fun x v : ℝ => w v * g ((1-v)*r+v*x)
  let D := fun x v : ℝ => w v*v * h ((1-v)*r+v*x)
  have cf (x) : Continuous (F x) := by unfold F; fun_prop
  have cd (x) : Continuous (D x) := by unfold D; fun_prop
  have cp : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := by unfold D; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=s-1) (b:=s+1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn cp.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (bound:=fun _ => C) (μ:=volume) (a:=0) (b:=1)
    (Icc_mem_nhds (show s-1<s by linarith) (show s<s+1 by linarith))
    (Eventually.of_forall fun x => (cf x).aestronglyMeasurable)
    ((cf s).intervalIntegrable _ _) (cd s).aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2
  · refine Eventually.of_forall fun v hv x hx => hC (x,v) ⟨hx,?_⟩
    rw [uIoc_of_le zero_le_one] at hv
    exact ⟨hv.1.le,hv.2⟩
  · refine Eventually.of_forall fun v _ x _ => ?_
    have hi := ((hasDerivAt_id' x).const_mul v).const_add ((1-v)*r)
    convert ((hg _).comp x hi).const_mul (w v) using 1
    <;> first | rfl | (try dsimp [D,F,Function.comp_def]); ring
lemma diag {g h k : ℝ → ℝ} (hh : Continuous h) (hk : Continuous k)
    (hg : ∀ x, HasDerivAt g (h x) x) (hd : ∀ x, HasDerivAt h (k x) x) (r : ℝ) :
    HasDerivAt (deriv (fun s => ∫ v in (0:ℝ)..1, g ((1-v)*r+v*s))) (k r/3) r := by
  have e : deriv (fun s => ∫ v in (0:ℝ)..1, g ((1-v)*r+v*s)) = av id h r := by
    funext s
    have ee : av (fun _ => 1) g r = (fun t => ∫ v in (0:ℝ)..1, g ((1-v)*r+v*t)) := by
      funext t; simp [av]
    have e0 := (dav (w:=fun _ => 1) continuous_const hh hg r s).deriv
    rw [ee] at e0
    simpa only [av,one_mul,id_eq] using e0
  rw [e]
  have d := dav continuous_id hk hd r r
  have t : av (fun v : ℝ => id v*v) k r r = k r/3 := by
    unfold av
    simp only [id_eq,show ∀ v : ℝ, (1-v)*r+v*r=r from fun v => by ring, ← sq]
    rw [intervalIntegral.integral_mul_const,integral_pow]
    norm_num <;> ring
  rw [t] at d
  exact d
end QiScalar
