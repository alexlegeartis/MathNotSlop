import Base
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Operator.Banach
open scoped BigOperators Topology
open Set Metric Filter TopologicalSpace MeasureTheory
namespace MM
noncomputable section
abbrev HC (d : ℕ) := NonemptyCompacts (V d)
def Body {d} (K : HC d) : Prop := body (K : Set (V d))
def vol {d} (K : Set (V d)) : ℝ := volume.real K
lemma vol_nonneg {d} (K : Set (V d)) : 0 ≤ vol K := ENNReal.toReal_nonneg
def prL {d k} (f : Fin k → V d) : V d →L[ℝ] V k where
  toLinearMap := {
    toFun := project f
    map_add' := by intro x y; ext i; exact dot_add_right _ _ _
    map_smul' := by intro a x; ext i; exact dot_smul_right _ _ _ }
  cont := continuous_project.comp (continuous_const.prodMk continuous_id)
@[simp] lemma prL_apply {d k} (f : Fin k → V d) (x : V d) : prL f x = project f x := rfl
def liftV {d k} (f : Fin k → V d) (y : V k) : V d := ∑ i, y i • f i
lemma project_lift {d k} {f : Fin k → V d} (hf : onFrame f) (y : V k) :
    project f (liftV f y) = y := by
  ext j
  change (prL f (∑ i, y i • f i)) j = _
  rw [map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,prL_apply,project]
  change ∑ i, y i * dot (f j) (f i) = y j
  calc
    _ = ∑ i : Fin k, y i * (if j=i then 1 else 0) := by
      apply Finset.sum_congr rfl; intro i _; rw [hf j i]
    _ = y j := by simp
lemma project_surj {d k} {f : Fin k → V d} (hf : onFrame f) :
    Function.Surjective (prL f) :=
  fun y => ⟨liftV f y, project_lift hf y⟩
def projC {d k} (f : Fin k → V d) (K : HC d) : HC k :=
  K.map (prL f) (prL f).continuous
@[simp] lemma projC_set {d k} (f : Fin k → V d) (K : HC d) :
    (projC f K : Set (V k)) = project f '' (K : Set (V d)) := rfl
lemma proj_body {d k} {K : HC d} (hK : Body K) {f : Fin k → V d} (hf : onFrame f) :
    Body (projC f K) := by
  refine ⟨(projC f K).isCompact,?_,?_⟩
  · exact hK.2.1.linear_image (prL f).toLinearMap
  have hopen := (prL f).isOpenMap (project_surj hf)
  obtain ⟨x,hx⟩ := hK.2.2
  refine ⟨project f x, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hs : project f x ∈ prL f '' interior (K : Set (V d)) := ⟨x,hx,rfl⟩
  exact Filter.mem_of_superset ((hopen _ isOpen_interior).mem_nhds hs)
    (Set.image_mono interior_subset)
lemma cut_closed {d} {K : Set (V d)} (hK : IsClosed K) (η : V d) (b : ℝ) :
    IsClosed (cut K η b) := by
  apply hK.inter
  exact isClosed_eq (continuous_dot.comp (continuous_const.prodMk continuous_id)) continuous_const
lemma cut_compact {d} {K : Set (V d)} (hK : IsCompact K) (η : V d) (b : ℝ) :
    IsCompact (cut K η b) :=
  hK.of_isClosed_subset (cut_closed hK.isClosed η b) (fun _ hx => hx.1)
lemma cut_convex {d} {K : Set (V d)} (hK : Convex ℝ K) (η : V d) (b : ℝ) :
    Convex ℝ (cut K η b) := by
  intro x hx y hy a c ha hc hac
  refine ⟨hK hx.1 hy.1 ha hc hac,?_⟩
  change dot η (a • x + c • y) = b
  rw [dot_add_right,dot_smul_right,dot_smul_right,hx.2,hy.2,← add_mul,hac,one_mul]
lemma proj_cut_subset {d k} (K : HC d) (f : Fin k → V d) (η : V d) (b : ℝ) :
    project f '' cut (K : Set (V d)) η b ⊆ (projC f K : Set (V k)) :=
  Set.image_mono (fun _ hx => hx.1)
lemma proj_cut_convex {d k} {K : HC d} (hK : Body K) (f : Fin k → V d) (η : V d) (b : ℝ) :
    Convex ℝ (project f '' cut (K : Set (V d)) η b) :=
  (cut_convex hK.2.1 η b).linear_image (prL f).toLinearMap
lemma proj_cut_compact {d k} (K : HC d) (f : Fin k → V d) (η : V d) (b : ℝ) :
    IsCompact (project f '' cut (K : Set (V d)) η b) :=
  (cut_compact K.isCompact η b).image (prL f).continuous
lemma unit_norm_le {d} {x : V d} (hx : unit x) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
  intro i
  have hh : x i * x i ≤ 1 := by
    calc
      _ ≤ dot x x := Finset.single_le_sum (f:=fun i => x i*x i)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ _)
      _ = 1 := hx
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
lemma frame_norm_le {d k} {f : Fin k → V d} (hf : onFrame f) : ‖f‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2 (fun i => ?_)
  apply unit_norm_le
  simpa [unit] using hf i i
lemma isClosed_unit {d} : IsClosed {u : V d | unit u} :=
  isClosed_eq (continuous_dot.comp (continuous_id.prodMk continuous_id)) continuous_const
lemma compact_unit {d} : IsCompact {u : V d | unit u} := by
  apply (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_unit,?_⟩)
  apply (Metric.isBounded_closedBall (x := (0 : V d)) (r := 1)).subset
  intro x hx
  simpa [Metric.mem_closedBall,dist_eq_norm] using unit_norm_le hx
lemma closed_frame {d k} : IsClosed {f : Fin k → V d | onFrame f} := by
  have h : {f : Fin k → V d | onFrame f} =
    ⋂ i : Fin k, ⋂ j : Fin k, {f | dot (f i) (f j) = if i=j then 1 else 0} := by
    ext f; simp [onFrame]
  rw [h]
  apply isClosed_iInter; intro i
  apply isClosed_iInter; intro j
  exact isClosed_eq (show Continuous (fun f : Fin k → V d => dot (f i) (f j)) from by
    unfold dot; fun_prop) continuous_const
lemma compact_frame {d k} : IsCompact {f : Fin k → V d | onFrame f} := by
  apply (isCompact_iff_isClosed_bounded.mpr ⟨closed_frame,?_⟩)
  apply (Metric.isBounded_closedBall (x := (0 : Fin k → V d)) (r := 1)).subset
  intro f hf
  simpa [Metric.mem_closedBall,dist_eq_norm] using frame_norm_le hf
lemma dot_bound {d} (x y : V d) : |dot x y| ≤ (d:ℝ)*‖x‖*‖y‖ := by
  unfold dot
  calc
    |∑ j, x j * y j| ≤ ∑ j, |x j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, (‖x‖*‖y‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]
lemma project_bound {d k} (f : Fin k → V d) (x : V d) : ‖project f x‖ ≤ d*‖f‖*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖dot (f i) x‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (dot_bound (f i) x).trans (by gcongr; exact norm_le_pi_norm f i)
lemma norm_proj_sub {d k} (f g : Fin k → V d) (x : V d) :
    ‖project f x - project g x‖ ≤ d*‖f-g‖*‖x‖ := by
  have h : project f x - project g x = project (f-g) x := by
    ext i
    exact (dot_sub_left (f i) (g i) x).symm
  rw [h]
  apply project_bound
end
end MM
