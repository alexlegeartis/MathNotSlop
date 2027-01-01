import Sard
open scoped Topology BigOperators
open Set Metric TopologicalSpace
namespace MM
noncomputable section
/-- Actual support heights on the Euclidean unit sphere. -/
def Height {d} (K : HC d) (h : V d → ℝ) : Prop :=
  ∀ u, unit u → ∃ x, supportAt (K : Set (V d)) u x ∧ dot u x = h u
def Grad {d} (h : V d → ℝ) (g : V d → V d) : Prop :=
  ∀ u v, HasDerivAt (fun t : ℝ => h (u+t • v)) (dot (g u) v) 0
def jet {d} (h : V d → ℝ) (g : V d → V d) (u : V d) : V d :=
  h u • u + (g u - dot u (g u) • u)
/-- Spherical Hessian plus support times the identity, evaluated on unit tangent v. -/
def curve {d} (h : V d → ℝ) (g : V d → V d) (p : V d × V d) : ℝ :=
  h p.1 - dot p.1 (g p.1) + dot p.2 ((fderiv ℝ g p.1) p.2)
def tangentPairs {d} : Set (V d × V d) := {p | orthoPair p.1 p.2}
def margin {d} (h : V d → ℝ) (a : V d) (r : ℝ) : Prop :=
  ∀ u, unit u → dot u a+r ≤ h u
def EvenH {d} (h : V d → ℝ) : Prop := ∀ u, h (-u) = h u
/-- Schneider (1993), Thm. 3.3.1 and subsequent C⁺ regularization, §2.5;
    smooth support approximation with its ambient smooth extension. -/
def SmoothApproximation : Prop :=
  ∀ (d : ℕ) (K : HC d), 2 ≤ d → Body K → ∀ ε : ℝ, 0<ε →
    ∃ (L : HC d) (h : V d → ℝ) (g : V d → V d),
      Body L ∧ dist L K < ε ∧ Height L h ∧ ContDiff ℝ 2 h ∧
      ContDiff ℝ 1 g ∧ Grad h g ∧ (∀ p ∈ tangentPairs, 0 < curve h g p) ∧
      (symmetric (K : Set (V d)) → EvenH h)
/-- The classical convex support-function criterion (Schneider 1993,
    Thm. 1.7.1, Thm. 1.5.10, Lem. 1.7.9, Lem. 2.5.1, Cor. 1.7.3).
    A positive Hessian on unit tangents and an interior ball margin give a
    full-dimensional body with differentiable support, and a unique maximizer. -/
def CurvatureRealization : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (h : V d → ℝ) (g : V d → V d),
    ContDiff ℝ 2 h → ContDiff ℝ 1 g → Grad h g →
    (∀ p ∈ tangentPairs, 0 < curve h g p) →
    (∃ (a : V d) (r : ℝ), 0<r ∧ margin h a r) →
    ∃ L : HC d, Body L ∧ (EvenH h → symmetric (L : Set (V d))) ∧
      ∀ u, unit u → uniqueSupport (L : Set (V d)) u (jet h g u)
/-- Schneider 1993 Thm. 1.8.11: Euclidean Hausdorff distance equals the uniform
    support-height difference; coordinate sup-norm Hausdorff distance is no larger. -/
def SupportMetric : Prop :=
  ∀ (d : ℕ) (K L : HC d) (hK hL : V d → ℝ),
    Body K → Body L → Height K hK → Height L hL →
    ∀ δ : ℝ, 0≤δ → (∀ u, unit u → |hK u-hL u| ≤ δ) → dist K L ≤ δ
lemma height_from_jet {d} {K : HC d} {h : V d → ℝ} {g : V d → V d}
    (hs : ∀ u, unit u → uniqueSupport (K : Set (V d)) u (jet h g u)) :
    Height K h := by
  intro u hu
  refine ⟨jet h g u,(hs u hu).1,?_⟩
  have hh : dot u u = 1 := hu
  simp [jet,dot_add_right,dot_smul_right,dot_sub_right,hh]
lemma height_margin {d} {K : HC d} (hK : Body K) {h : V d → ℝ} (hh : Height K h) :
    ∃ (a : V d) (r : ℝ), 0 < r ∧ margin h a r := by
  obtain ⟨a,ha⟩ := hK.2.2
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  refine ⟨a,r/2,by positivity,?_⟩
  intro u hu
  have hnorm := unit_norm_le hu
  have hdist : dist (a+(r/2) • u) a < r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    nlinarith
  obtain ⟨x,hx,hx'⟩ := hh u hu
  have h := hx.2 _ (hball hdist)
  have he : dot u u = 1 := hu
  simpa [dot_add_right,dot_smul_right,he,hx'] using h
lemma compact_tangent {d} : IsCompact (@tangentPairs d) := by
  have he : (@tangentPairs d) = ({u : V d | unit u} ×ˢ {u : V d | unit u}) ∩
       {p : V d × V d | dot p.1 p.2=0} := by
    ext p; simp [tangentPairs,orthoPair,and_assoc]
  rw [he]
  exact (compact_unit.prod compact_unit).inter_right
    (isClosed_eq continuous_dot continuous_const)
lemma curve_cont {d} {h : V d → ℝ} {g : V d → V d}
    (hh : Continuous h) (hg : ContDiff ℝ 1 g) : Continuous (curve h g) := by
  unfold curve
  have h₁ : Continuous (fun p : V d × V d => dot p.1 (g p.1)) :=
    continuous_dot.comp (continuous_fst.prodMk (hg.continuous.comp continuous_fst))
  have h₀ : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have h₂ : Continuous (fun p : V d × V d => dot p.2 ((fderiv ℝ g p.1) p.2)) :=
    continuous_dot.comp (continuous_snd.prodMk ((h₀.comp continuous_fst).clm_apply continuous_snd))
  exact ((hh.comp continuous_fst).sub h₁).add h₂
lemma smooth_jet {d} {h : V d → ℝ} {g : V d → V d}
    (hh : ContDiff ℝ 1 h) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (jet h g) := by
  unfold jet
  have hh' : ContDiff ℝ 1 (fun u => dot u (g u)) :=
    ((@smooth_dot d).of_le le_top).comp (contDiff_id.prodMk hg)
  fun_prop
/-- Compact tube argument for uniform small perturbations. -/
lemma positive_tube {I X : Type} [Fintype I] [TopologicalSpace X]
    {C : Set X} (hC : IsCompact C) {F : (I → ℝ) × X → ℝ}
    (hF : Continuous F) (h₀ : ∀ x ∈ C, 0 < F (0,x)) :
    ∃ r : ℝ, 0<r ∧ ∀ c : I → ℝ, ‖c‖ < r → ∀ x ∈ C, 0 < F (c,x) := by
  let U := {p | 0 < F p}
  have hU : IsOpen U := isOpen_lt continuous_const hF
  have hsub : ({0} : Set (I → ℝ)) ×ˢ C ⊆ U := by
    rintro ⟨c,x⟩ ⟨hc,hx⟩
    have hc' : c=0 := hc
    subst c
    exact h₀ x hx
  obtain ⟨V,W,hV,hW,h0,hCW,hVW⟩ := generalized_tube_lemma isCompact_singleton hC hU hsub
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV 0 (h0 (mem_singleton _))
  refine ⟨r,hr,fun c hc x hx => hVW ⟨hrV ?_,hCW hx⟩⟩
  simpa [mem_ball,dist_eq_norm] using hc
end
end MM
