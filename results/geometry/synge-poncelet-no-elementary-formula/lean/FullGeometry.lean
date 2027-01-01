import GeometryLimit
import Cast
import Orbit
open Filter Topology
namespace Synge
noncomputable section
lemma g_analytic_orbit {z : ℝ} (hz : Good z) (n : ℕ) :
    AnalyticAt ℂ g (t^n*(z:ℂ)) := by
  have hp := ph_bounds hz n
  have hs := (sin_bounds hp.1 hp.2).1.ne'
  have hc := (cos_pos_range hp.1 hp.2).ne'
  unfold g
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · rw [←ph_cast,←Complex.ofReal_sin,←Complex.ofReal_cos]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hs))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc))
lemma X_analytic_real {z : ℝ} (hz : Good z) : AnalyticAt ℂ Xgerm (z:ℂ) := by
  unfold Xgerm S
  have hp : AnalyticAt ℂ P (z:ℂ) := by unfold P; fun_prop
  exact hp.mul (normal_orbit t_norm g_analytic (g_analytic_orbit hz))
def angleParam (A : ℝ) : ℝ := A/2-Real.pi/6
def angleLim (A : ℝ) : ℝ := lim (angleParam A)
lemma good_angle {A : ℝ} (hA : 0<A) (hA' : A<Real.pi) : Good (angleParam A) := by
  unfold angleParam Good ph
  simp only [pow_zero,one_mul]
  constructor <;> linarith
lemma initial_angle {A : ℝ} (hA : 0<A) (hA' : A<Real.pi) (i : Fin 3) :
    vertex (angleParam A) 0 i =
      if i=0 then (1,0) else if i=1 then (-Real.cos A,Real.sin A)
      else (-Real.cos A,-Real.sin A) := by
  rw [vertex_initial (good_angle hA hA'),normVertex_initial]
  have h : 2*(Real.pi/6+angleParam A)=A := by unfold angleParam; ring
  rw [h]
theorem original_family {A : ℝ} (hA : 0<A) (hA' : A<Real.pi) :
    (∀ i : Fin 3, vertex (angleParam A) 0 i =
      if i=0 then (1,0) else if i=1 then (-Real.cos A,Real.sin A)
      else (-Real.cos A,-Real.sin A)) ∧
    (∀ n i, touch (angleParam A) n i=vertex (angleParam A) (n+1) i) ∧
    (∀ i, Tendsto (fun n => vertex (angleParam A) n i) atTop (𝓝 (angleLim A,0))) ∧
    (angleLim A : ℂ)=Xgerm (angleParam A : ℂ) ∧
    AnalyticAt ℂ Xgerm (angleParam A : ℂ) := by
  have hg := good_angle hA hA'
  exact ⟨initial_angle hA hA',fun n i => step_contact hg n i,
    fun i => vertex_tendsto hg i,lim_cast _,X_analytic_real hg⟩
end
end Synge
