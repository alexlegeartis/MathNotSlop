import Positive
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
def A3Map (ν : Measure Ξ) (S : Ξ→Ξ) (A : Ξ→Vec ι→Mat ι) : Prop :=
  ∃ N : ℕ,0<N ∧ ∀ᵐ e ∂ν,∀ n≥N,∀ x,NN x→MPP (nonlinearProd S A n e x)
def critGrowthMap (ν : Measure Ξ) (S : Ξ→Ξ) (B : Ξ→Mat ι) : Prop :=
  ∀ᵐ e ∂ν,Tendsto (fun n : ℕ=>Real.log (matrixMass (linProd S B n e))/(n:ℝ)) atTop (𝓝 0)
def ErgodicMap (ν : Measure Ξ) (S : Ξ→Ξ) : Prop :=
  ∀ s : Set Ξ,MeasurableSet s→(∀ᵐe ∂ν,S e∈s↔e∈s)→ν s=0 ∨ ν s=1
def liftA (p : Ω→Ξ) (A : Ξ→Vec ι→Mat ι) : Ω→Vec ι→Mat ι := fun e=>A (p e)

theorem traj_factor (T : Ω→Ω) (S : Ξ→Ξ) (p : Ω→Ξ) (hp : ∀e,p (T e)=S (p e))
    (A : Ξ→Vec ι→Mat ι) (n : ℕ) (e : Ω) (x : Vec ι) :
    traj T (liftA p A) n e x=traj S A n (p e) x := by
  induction n generalizing e x with
  | zero=>rfl
  | succ n ih=>rw [traj,traj,ih,hp]; rfl

theorem nonlinear_factor (T : Ω→Ω) (S : Ξ→Ξ) (p : Ω→Ξ) (hp : ∀e,p (T e)=S (p e))
    (A : Ξ→Vec ι→Mat ι) (n : ℕ) (e : Ω) (x : Vec ι) :
    nonlinearProd T (liftA p A) n e x=nonlinearProd S A n (p e) x := by
  induction n generalizing e x with
  | zero=>rfl
  | succ n ih=>rw [nonlinearProd,nonlinearProd,ih,hp]; rfl

theorem linear_factor (T : Ω→Ω) (S : Ξ→Ξ) (p : Ω→Ξ) (hp : ∀e,p (T e)=S (p e))
    (B : Ξ→Mat ι) (n : ℕ) (e : Ω) :
    linProd T (B∘p) n e=linProd S B n (p e) := by
  induction n generalizing e with
  | zero=>rfl
  | succ n ih=>rw [linProd,linProd,ih,hp]; rfl

theorem logPlus_measurable : Measurable logPlus := ENNReal.measurable_ofReal.comp Real.measurable_log
theorem logMinus_measurable : Measurable logMinus := by
  unfold logMinus
  exact Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const
    (ENNReal.measurable_ofReal.comp Real.measurable_log.neg)

theorem A2_factor (μ : Measure Ω) (ν : Measure Ξ) (p : Ω→Ξ)
    (hp : MeasurePreserving p μ ν) (A : Ξ→Vec ι→Mat ι) (h : A2 ν A) :
    A2 μ (liftA p A) := by
  obtain ⟨V,α,β,hV,hα,hβ,hnn,hcon,hlog,hβlog⟩ := h
  refine ⟨V,α∘p,β∘p,hV,hα.comp hp.measurable,hβ.comp hp.measurable,fun e=>hnn (p e),fun e x hx=>hcon (p e) x hx,?_,?_⟩
  · have hP := lintegral_map (logPlus_measurable.comp hα) hp.measurable (μ:=μ)
    have hM := lintegral_map (logMinus_measurable.comp hα) hp.measurable (μ:=μ)
    rw [hp.map_eq] at hP hM
    simp only [Function.comp_apply] at hP hM ⊢
    rw [← hP,← hM]
    exact hlog
  · have hb := lintegral_map (logPlus_measurable.comp hβ) hp.measurable (μ:=μ)
    rw [hp.map_eq] at hb
    simp only [Function.comp_apply] at hb ⊢
    rw [← hb]
    exact hβlog

theorem Borel_factor (p : Ω→Ξ) (hp : Measurable p) (A : Ξ→Vec ι→Mat ι) (h : BorelMat A) :
    BorelMat (liftA p A) :=
  h.comp ((hp.comp measurable_fst).prodMk measurable_snd)

theorem A3_factor (μ : Measure Ω) (ν : Measure Ξ) (T : Ω ≃ᵐ Ω) (S : Ξ→Ξ) (p : Ω→Ξ)
    (hp : MeasurePreserving p μ ν) (hcomm : ∀e,p (T e)=S (p e)) (A : Ξ→Vec ι→Mat ι)
    (h : A3Map ν S A) : A3 μ T (liftA p A) := by
  obtain ⟨N,hN,h⟩ := h
  refine ⟨N,hN,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae h] with e he
  intro n hn x hx
  rw [nonlinear_factor T S p hcomm A]
  exact he n hn x hx

theorem critGrowth_factor (μ : Measure Ω) (ν : Measure Ξ) (T : Ω ≃ᵐ Ω) (S : Ξ→Ξ) (p : Ω→Ξ)
    (hp : MeasurePreserving p μ ν) (hcomm : ∀e,p (T e)=S (p e)) (B : Ξ→Mat ι)
    (h : critGrowthMap ν S B) : critGrowth μ T (B∘p) := by
  unfold critGrowthMap at h
  unfold critGrowth
  filter_upwards [hp.quasiMeasurePreserving.ae h] with e he
  have heq : (fun n : ℕ=>Real.log (matrixMass (linProd T (B∘p) n e))/(n:ℝ)) =
      (fun n : ℕ=>Real.log (matrixMass (linProd S B n (p e)))/(n:ℝ)) := by
    funext n; rw [linear_factor T S p hcomm B]
  rw [heq]
  exact he

end
end BS
