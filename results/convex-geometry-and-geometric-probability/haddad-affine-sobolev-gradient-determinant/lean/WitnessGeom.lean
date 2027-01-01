import Sobolev
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
local instance (P : Prop) : Decidable P := Classical.propDecidable P
variable {n : ℕ}
-- The tent on the unit cube in the ordinary sup norm of the coordinate space.
def tent (x : V n) : ℝ := max (1 - ‖x‖) 0
def active (i : Fin n) : Set (V n) :=
  {x | 0 < |x i| ∧ |x i| < 1 ∧ ∀ j ≠ i, |x j| < |x i|}
def tg (x : V n) : V n := fun i => if x ∈ active i then (if 0 < x i then -1 else 1) else 0
lemma active_open (i : Fin n) : IsOpen (active i) := by
  have h : active i = {x : V n | 0 < |x i|} ∩ {x : V n | |x i| < 1} ∩
      (⋂ j : Fin n, if j=i then Set.univ else {x : V n | |x j| < |x i|}) := by
    ext x; simp [active, and_assoc]
  rw [h]; refine ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)).inter ?_
  apply isOpen_iInter_of_finite; intro j; split
  · exact isOpen_univ
  · exact isOpen_lt (by fun_prop) (by fun_prop)
lemma active_uniq {x : V n} {i j : Fin n} (hi : x ∈ active i) (hj : x ∈ active j) : i=j := by
  by_contra h; exact (lt_asymm (hi.2.2 j (Ne.symm h)) (hj.2.2 i h))
lemma active_norm {x : V n} {i : Fin n} (h : x ∈ active i) : ‖x‖ = |x i| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro j; rw [Real.norm_eq_abs]; by_cases hj : j=i
    · simp [hj]
    · exact (h.2.2 j hj).le
  · exact norm_le_pi_norm x i
lemma active_tent_eq {x : V n} {i : Fin n} (h : x ∈ active i) : tent x = 1 - |x i| := by
  unfold tent; rw [active_norm h,max_eq_left (by linarith [h.2.1])]
lemma tg_active {x : V n} {i : Fin n} (hi : x ∈ active i) :
    tg x = (if 0<x i then (-1:ℝ) else 1) • axis i := by
  funext j
  by_cases hj : j=i
  · subst j; simp [tg,hi,axis]
  · have hj' : x ∉ active j := fun h => hj (active_uniq h hi)
    simp [tg,hj',axis,hj]
lemma tg_inactive {x : V n} (h : ∀ i, x ∉ active i) : tg x = 0 := by
  funext i; simp [tg,h i]
lemma tg_measurable : Measurable (tg : V n → V n) := by
  apply measurable_pi_lambda; intro i; unfold tg
  exact Measurable.ite (active_open i).measurableSet (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i)) measurable_const measurable_const) measurable_const
lemma tent_lipschitz : LipschitzWith 1 (tent : V n → ℝ) := by
  unfold tent
  have hc : LipschitzWith 0 (fun _ : V n => (1:ℝ)) := LipschitzWith.const _
  simpa using (hc.sub (lipschitzWith_one_norm : LipschitzWith 1 (norm : V n → ℝ))).max_const 0
lemma tent_cont : Continuous (tent : V n → ℝ) := by unfold tent; fun_prop
lemma tent_compact : HasCompactSupport (tent : V n → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V n) 1) ?_
  intro x hx
  change tent x ≠ 0 at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (by simp [tent, max_eq_right (by linarith : 1-‖x‖≤0)])
lemma tent_nz [Nonempty (Fin n)] : NZ (tent : V n → ℝ) := by
  intro h; have he := (Continuous.ae_eq_iff_eq (μ:=volume) tent_cont continuous_const).mp h
  have h0 := congrFun he 0
  simp [tent] at h0

lemma active_nonempty (i : Fin n) : (active i).Nonempty := by
  refine ⟨(1/2:ℝ) • axis i, ?_⟩
  simp only [active, Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, axis, if_true, mul_one]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro j hj; simp [hj]

lemma active_subset_ball (i : Fin n) : active i ⊆ Metric.closedBall (0:V n) 1 := by
  intro x h
  rw [Metric.mem_closedBall, dist_zero_right, active_norm h]
  exact h.2.1.le
lemma active_measure_pos (i : Fin n) : 0 < (volume : Measure (V n)) (active i) :=
  (active_open i).measure_pos volume (active_nonempty i)
lemma active_measure_lt_top (i : Fin n) : (volume : Measure (V n)) (active i) < ∞ :=
  (measure_mono (active_subset_ball i)).trans_lt measure_closedBall_lt_top

lemma active_perm (e : Equiv.Perm (Fin n)) (i : Fin n) :
    (fun x : V n => fun k => x (e k)) ⁻¹' active i = active (e i) := by
  ext x
  change (0 < |x (e i)| ∧ |x (e i)| < 1 ∧ ∀ j ≠ i, |x (e j)| < |x (e i)|) ↔
    (0 < |x (e i)| ∧ |x (e i)| < 1 ∧ ∀ j ≠ e i, |x j| < |x (e i)|)
  constructor
  · rintro ⟨h0,h1,h⟩; refine ⟨h0,h1,?_⟩
    intro j hj; obtain ⟨k,rfl⟩ := e.surjective j
    exact h k (fun hki => hj (congrArg e hki))
  · rintro ⟨h0,h1,h⟩; exact ⟨h0,h1,fun j hj => h (e j) (e.injective.ne hj)⟩

lemma active_equal_mass (i j : Fin n) : (volume : Measure (V n)) (active i) = volume (active j) := by
  let e := Equiv.swap i j
  have hm := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have hev : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm : V n → V n) = fun x k => x (e k) := by
    funext x k
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e.symm x (e k)
  have he := hm.measure_preimage (active_open i).measurableSet.nullMeasurableSet
  rw [hev, active_perm] at he
  simpa [e] using he.symm

lemma tg_coordinate_square (x : V n) (i : Fin n) : tg x i ^ 2 = (if x ∈ active i then (1:ℝ) else 0) := by
  unfold tg; by_cases h : x ∈ active i <;> simp [h] <;> split <;> norm_num
lemma tg_radius_active {x : V n} {i : Fin n} (h : x ∈ active i) : radius (tg x) = 1 := by
  rw [tg_active h, radius_smul, radius_axis]
  split <;> norm_num
lemma tg_radius_inactive {x : V n} (h : ∀ i, x ∉ active i) : radius (tg x) = 0 := by rw [tg_inactive h]; exact radius_eq_zero.mpr rfl

-- Standard Lipschitz-to-weak-gradient fact (Kinnunen, Thm 3.31 with ACL Thm 2.36):
-- compactly supported Lipschitz f, whose derivative is gradCLM g almost everywhere,
-- belongs to W^{1,p} with weak gradient g for every finite p>=1.
def LipSobolev (n : ℕ) : Prop := ∀ p : ℝ, 1 ≤ p → ∀ (f : V n → ℝ) (g : V n → V n),
  LipschitzWith 1 f → HasCompactSupport f → Measurable g →
  (∀ᵐ x ∂volume, HasFDerivAt f (gradCLM (g x)) x) → Sobolev p f g

lemma gradCLM_axis (i : Fin n) : gradCLM (axis i) = ContinuousLinearMap.proj i := by
  ext x; simp [gradCLM_apply, dotProduct, axis]
lemma gradCLM_scale (r : ℝ) (v : V n) : gradCLM (r • v) = r • gradCLM v := by
  ext x; simp [gradCLM_apply, dotProduct, Finset.mul_sum, mul_assoc]
lemma gradCLM_zero : gradCLM (0 : V n) = 0 := by ext x; simp [gradCLM_apply, dotProduct]

lemma tent_deriv_active {x : V n} {i : Fin n} (h : x ∈ active i) :
    HasFDerivAt tent (gradCLM (tg x)) x := by
  by_cases hp : 0 < x i
  · rw [tg_active h, if_pos hp, gradCLM_scale, gradCLM_axis]
    change HasFDerivAt tent ((-1:ℝ) • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i)) x
    rw [show ((-1:ℝ) • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i)) = -(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i) from by ext y; simp]
    have hd' : HasFDerivAt (fun y : V n => 1-y i) (-(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i)) x :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).hasFDerivAt.const_sub 1
    apply hd'.congr_of_eventuallyEq
    have hne := ((active_open i).inter (isOpen_lt continuous_const (continuous_apply i))).mem_nhds ⟨h,hp⟩
    filter_upwards [hne] with y hy
    rw [active_tent_eq hy.1, abs_of_pos hy.2]
  · have hn : x i < 0 := lt_of_le_of_ne (le_of_not_gt hp) (by
        intro he; have hh := h.1; simp [he] at hh)
    rw [tg_active h, if_neg hp, gradCLM_scale, gradCLM_axis, one_smul]
    have hd' : HasFDerivAt (fun y : V n => 1+y i) (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i) x :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).hasFDerivAt.const_add 1
    apply hd'.congr_of_eventuallyEq
    have hne := ((active_open i).inter (isOpen_lt (continuous_apply i) continuous_const)).mem_nhds ⟨h,hn⟩
    filter_upwards [hne] with y hy
    rw [active_tent_eq hy.1, abs_of_neg hy.2, sub_neg_eq_add]

lemma tent_deriv_outside {x : V n} (h : 1 < ‖x‖) : HasFDerivAt tent (gradCLM (tg x)) x := by
  have hnone : ∀ i, x ∉ active i := fun i hi => by linarith [active_norm hi, hi.2.1]
  rw [tg_inactive hnone, gradCLM_zero]
  apply (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
  exact max_eq_right (by linarith : 1 - ‖y‖ ≤ 0)
end Haddad
