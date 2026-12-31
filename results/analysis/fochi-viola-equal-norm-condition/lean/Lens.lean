import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Filter Metric
open scoped Topology
namespace FochiViola
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The centrally symmetric feasible lens centered at zero. -/
def lens (x : E) (r : ℝ) : Set E := {v | ‖x+v‖≤r ∧ ‖x-v‖≤r}

theorem lens_convex (x : E) (r : ℝ) : Convex ℝ (lens x r) := by
  intro u hu v hv a b ha hb hab
  change ‖x+u‖≤r ∧ ‖x-u‖≤r at hu
  change ‖x+v‖≤r ∧ ‖x-v‖≤r at hv
  change ‖x+(a•u+b•v)‖≤r ∧ ‖x-(a•u+b•v)‖≤r
  have Hplus : a•(x+u)+b•(x+v)=(a+b)•x+(a•u+b•v) := by module
  have Hminus : a•(x-u)+b•(x-v)=(a+b)•x-(a•u+b•v) := by module
  rw [hab,one_smul] at Hplus Hminus
  constructor
  · rw [←Hplus]
    calc
      _ ≤ ‖a•(x+u)‖+‖b•(x+v)‖ := norm_add_le _ _
      _ = a*‖x+u‖+b*‖x+v‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hv.1 hb)
      _ = r := by rw [←add_mul,hab,one_mul]
  · rw [←Hminus]
    calc
      _ ≤ ‖a•(x-u)‖+‖b•(x-v)‖ := norm_add_le _ _
      _ = a*‖x-u‖+b*‖x-v‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = r := by rw [←add_mul,hab,one_mul]

omit [NormedSpace ℝ E] in
theorem lens_closed (x : E) (r : ℝ) : IsClosed (lens x r) :=
  (isClosed_le (continuous_const.add continuous_id).norm continuous_const).inter
    (isClosed_le (continuous_const.sub continuous_id).norm continuous_const)

omit [NormedSpace ℝ E] in
theorem lens_symmetric (x : E) (r : ℝ) (v : E) (hv : v∈lens x r) : -v∈lens x r := by
  change ‖x+v‖≤r ∧ ‖x-v‖≤r at hv
  change ‖x+(-v)‖≤r ∧ ‖x-(-v)‖≤r
  simpa [sub_eq_add_neg] using hv.symm

omit [NormedSpace ℝ E] in
theorem lens_nhds (x : E) {r : ℝ} (h : ‖x‖<r) : lens x r∈𝓝 (0:E) := by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0:E) (sub_pos.mpr h)) ?_
  intro v hv
  rw [Metric.mem_ball,dist_zero_right] at hv
  change ‖x+v‖≤r ∧ ‖x-v‖≤r
  exact ⟨by linarith [norm_add_le x v],by linarith [norm_sub_le x v]⟩

omit [NormedSpace ℝ E] in
theorem lens_bound (x : E) (r : ℝ) : lens x r⊆closedBall (0:E) (r+‖x‖) := by
  intro v hv
  rw [mem_closedBall,dist_zero_right]
  change ‖x+v‖≤r ∧ ‖x-v‖≤r at hv
  have H : x+v-x=v := by abel
  rw [←H]
  linarith [norm_sub_le (x+v) x,hv.1]

theorem lens_gauge_pos (x : E) {r : ℝ} (h : ‖x‖<r) {v : E} (hv : v≠0) :
    0<gauge (lens x r) v := by
  have hp : 0<r+‖x‖ := by linarith [norm_nonneg x]
  have hb : ‖v‖/(r+‖x‖)≤gauge (lens x r) v :=
    le_gauge_of_subset_closedBall (absorbent_nhds_zero (lens_nhds x h)) hp.le (lens_bound x r)
  exact (div_pos (norm_pos_iff.mpr hv) hp).trans_le hb

theorem lens_gauge_even (x : E) (r : ℝ) (v : E) :
    gauge (lens x r) (-v)=gauge (lens x r) v :=
  gauge_neg (lens_symmetric x r) v

theorem lens_gauge_continuous (x : E) {r : ℝ} (h : ‖x‖<r) :
    Continuous (gauge (lens x r)) := continuous_gauge (lens_convex x r) (lens_nhds x h)

def radial (x : E) (r : ℝ) (v : E) : E := (gauge (lens x r) v)⁻¹ • v

theorem radial_odd (x : E) (r : ℝ) (v : E) : radial x r (-v)= -radial x r v := by
  simp [radial,lens_gauge_even]

theorem radial_gauge (x : E) {r : ℝ} (h : ‖x‖<r) {v : E} (hv : v≠0) :
    gauge (lens x r) (radial x r v)=1 := by
  have hp := lens_gauge_pos x h hv
  rw [radial,gauge_smul_of_nonneg (inv_nonneg.mpr hp.le)]
  simp [hp.ne']

/-- If the gauge is one, both translated norms are at most r, and
at least one is exactly r. No smoothness or compactness is needed. -/
theorem lens_gauge_one (x : E) {r : ℝ} (h : ‖x‖<r) {v : E}
    (hv : gauge (lens x r) v=1) :
    ‖x+v‖≤r ∧ ‖x-v‖≤r ∧ (‖x+v‖=r ∨ ‖x-v‖=r) := by
  have H := (gauge_eq_one_iff_mem_frontier (lens_convex x r) (lens_nhds x h)).mp hv
  change v∈closure (lens x r) \ interior (lens x r) at H
  rw [(lens_closed x r).closure_eq] at H
  have hm : ‖x+v‖≤r ∧ ‖x-v‖≤r := H.1
  refine ⟨hm.1,hm.2,?_⟩
  by_contra hn
  push Not at hn
  have h1 := lt_of_le_of_ne hm.1 hn.1
  have h2 := lt_of_le_of_ne hm.2 hn.2
  let U : Set E := {w | ‖x+w‖<r ∧ ‖x-w‖<r}
  have hopen : IsOpen U := (isOpen_lt (continuous_const.add continuous_id).norm continuous_const).inter
    (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const)
  have hu : v∈U := ⟨h1,h2⟩
  have hsub : U⊆lens x r := fun w hw=>⟨hw.1.le,hw.2.le⟩
  exact H.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds hu) hsub))

theorem radial_boundary (x : E) {r : ℝ} (h : ‖x‖<r) {v : E} (hv : v≠0) :
    ‖x+radial x r v‖≤r ∧ ‖x-radial x r v‖≤r ∧
      (‖x+radial x r v‖=r ∨ ‖x-radial x r v‖=r) :=
  lens_gauge_one x h (radial_gauge x h hv)

theorem radial_comp_continuous {Z : Type*} [TopologicalSpace Z] (x : E) {r : ℝ}
    (h : ‖x‖<r) {f : Z→E} (hf : Continuous f) (hn : ∀u,f u≠0) :
    Continuous (fun u=>radial x r (f u)) := by
  have H := (lens_gauge_continuous x h).comp hf
  have H' := H.inv₀ (fun u=>(lens_gauge_pos x h (hn u)).ne')
  exact H'.smul hf

end
end FochiViola
