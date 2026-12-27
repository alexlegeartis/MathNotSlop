import BarNatan.Scalar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Analyticity of the pointwise root, via the triangular map (z,u) ↦ (z,G z u). -/
noncomputable section
open Filter
open scoped Topology
namespace BarNatan

def selected (z : Plane) : ℝ := (unique_scalar z).choose

lemma selected_eq (z : Plane) : G z (selected z) = 1 := (unique_scalar z).choose_spec.1

lemma eq_selected {z : Plane} {u : ℝ} (h : G z u = 1) : u = selected z :=
  (unique_scalar z).choose_spec.2 u h

private abbrev Space := Plane × ℝ

private def graphMap (w : Space) : Space := (w.1, G w.1 w.2)

private lemma vertical (z : Plane) (u : ℝ) :
    fderiv ℝ (fun w : Space => G w.1 w.2) (z,u) (0,1) = deriv (G z) u := by
  have hv : HasDerivAt (fun r => (z,r)) ((0,1) : Space) u := by
    simpa using ((hasDerivAt_const u z).hasFDerivAt.prodMk
      (hasDerivAt_id' u).hasFDerivAt).hasDerivAt
  exact (((analytic_G (z,u)).differentiableAt.hasFDerivAt.comp_hasDerivAt u hv).deriv).symm

private lemma invertible (w : Space) :
    ∃ i : Space ≃L[ℝ] Space, fderiv ℝ graphMap w = i.toContinuousLinearMap := by
  let D := fderiv ℝ (fun w : Space => G w.1 w.2) w
  let T := (ContinuousLinearMap.fst ℝ Plane ℝ).prod D
  have hT : fderiv ℝ graphMap w = T :=
    ((ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.prodMk
      (analytic_G w).differentiableAt.hasFDerivAt).fderiv
  have hinj : T.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,r⟩ he
    change (x, D (x,r)) = ((0,0) : Space) at he
    obtain ⟨rfl, hr⟩ := Prod.mk.inj he
    have hn : D (0,1) ≠ 0 := by
      unfold D
      rw [vertical w.1 w.2]
      exact (deriv_G_pos _ _).ne'
    have hs : r * D (0,1) = 0 := by
      simpa only [smul_eq_mul] using (D.map_smul r ((0,1) : Space)).symm.trans (by simpa using hr)
    rw [(mul_eq_zero.mp hs).resolve_right hn]
    rfl
  have hsurj : T.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hinj))
  exact ⟨ContinuousLinearEquiv.ofBijective T hinj hsurj, hT⟩

theorem analytic_selected : Analytic selected := by
  intro z
  let w := (z, selected z)
  have hw : graphMap w = (z,1) := Prod.ext rfl (selected_eq z)
  have ha : AnalyticAt ℝ graphMap w := analyticAt_fst.prod (analytic_G w)
  obtain ⟨i, hi⟩ := invertible w
  have hd : HasStrictFDerivAt graphMap i.toContinuousLinearMap w := hi ▸ ha.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph graphMap
  have hsrc : w ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have he : AnalyticAt ℝ e.symm (z,1) := by
    rw [← hw]
    exact e.analyticAt_symm' hsrc ha hi
  have ht : (z,(1:ℝ)) ∈ e.target := by rw [← hw]; exact e.map_source hsrc
  have hc : AnalyticAt ℝ (fun z : Plane => (z, (1:ℝ))) z := analyticAt_id.prod analyticAt_const
  apply (analyticAt_snd.comp (he.comp (f := fun y : Plane => (y,(1:ℝ))) hc)).congr
  filter_upwards [hc.continuousAt.eventually (e.open_target.mem_nhds ht)] with y hy
  have h : graphMap (e.symm (y,1)) = (y,1) := e.right_inv hy
  have h₁ : (e.symm (y,1)).1 = y := congrArg Prod.fst h
  have h₂ : G (e.symm (y,1)).1 (e.symm (y,1)).2 = 1 := congrArg Prod.snd h
  rw [h₁] at h₂
  exact eq_selected h₂

end BarNatan
