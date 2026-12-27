module

public import Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.Existence
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative

@[expose] public section

/-! A uniform Taylor estimate on the closed initial slab. The compact unit
bundle argument follows the strategy of DifferentialGeometry's
MetricFamilySmoothOn.exists_inner_time_deriv_bound. Both derivatives here
are taken within the slab, in particular at its *left* endpoint. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Coordinates DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.TensorField
open Bundle Set
open scoped Manifold ContDiff
namespace Katz.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Joint parameter regularity and the Ricci-flow equation on the full tensor. -/
structure Solution [T2Space M] [I.Boundaryless] (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) : Prop where
  positive : 0 < T
  start : g 0 = q
  smooth : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M ↦ chartGramMatrix (g p.1) x p.2 i j)
      (Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x).baseSet)
  equation : ∀ t ∈ Ico 0 T, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivWithinAt (fun s ↦ (g s).inner x v w)
      (-2 * ricciTensor (g t) x v w) (Ici 0) t

variable (I M) in
abbrev Form := ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ

def Smooth (A : Form I M) (K : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M ↦ (⟨p.2, A p.1 p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (K ×ˢ univ)

def dt (K : Set ℝ) (A : Form I M) : Form I M :=
  fun t x ↦ derivWithin (fun s ↦ A s x) K t

variable {K : Set ℝ} {A : Form I M}

omit [FiniteDimensional ℝ E] in
theorem Smooth.diff (h : Smooth A K) (hK : UniqueDiffOn ℝ K) : Smooth (dt K A) K := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    fun _ ↦ inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : ∀ x : M, NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    fun _ ↦ inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  unfold Smooth at h
  exact h.fiberwise_time_derivWithin (f := A) hK (by simp)

omit [FiniteDimensional ℝ E] in
theorem Smooth.eval (h : Smooth A K) {t : ℝ} (ht : t ∈ K) (x : M) (v : TangentSpace I x) :
    HasDerivWithinAt (fun s ↦ A s x v v) (dt K A t x v v) K t := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    fun _ ↦ inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : ∀ y : M, NormedSpace ℝ (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    fun _ ↦ inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  have hs : ContDiffWithinAt ℝ ∞ (fun s ↦ A s x) K t :=
    ContMDiffWithinAt.fiberwise_time_contDiffWithinAt (I := I) (f := A)
      (F := E →L[ℝ] E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      (h (t,x) ⟨ht,mem_univ _⟩) (mem_univ _)
  have hc := hasDerivWithinAt_const t K v
  simpa only [dt, map_zero, zero_apply, add_zero] using
    (((hs.differentiableWithinAt (by simp)).hasDerivWithinAt.clm_apply hc).clm_apply hc)

variable [CompactSpace M] [T2Space M]

theorem Smooth.bound (h : Smooth A K) (hK : IsCompact K) (q : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |A t x v v| ≤ C * q.inner x v v := by
  let U := MetricUnitTangent (I := I) (M := M) q
  let b (p : K × U) : M := p.2.1.proj
  let u (p : K × U) : TangentSpace I (b p) := p.2.1.2
  have hc : Continuous (fun p : K × U ↦ (⟨b p, u p⟩ : TangentBundle I M)) :=
    continuous_subtype_val.comp continuous_snd
  have hbase := (FiberBundle.continuous_proj E (TangentSpace I)).comp hc
  have hpair : Continuous (fun p : K × U ↦ (⟨b p, A p.1.1 (b p) (u p) (u p)⟩ :
      TotalSpace ℝ (Bundle.Trivial M ℝ))) := (continuousOn_univ.mp ((show ContMDiffOn _ _ _ _ _ from h).continuousOn.comp
    ((continuous_subtype_val.comp (continuous_fst (Y := U))).prodMk hbase).continuousOn
    (fun p _ ↦ ⟨p.1.2, mem_univ _⟩))).clm_bundle_apply₂ (F₁ := E) (F₂ := E) hc hc
  have hf : Continuous (fun p : K × U ↦ A p.1.1 (b p) (u p) (u p)) := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have hp := hpair.continuousAt (x := p)
    rw [FiberBundle.continuousAt_totalSpace] at hp
    exact hp.2
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : CompactSpace U := isCompact_univ_iff.mp (metricUnit_compact q)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht ↦ ?_⟩
  let tensor : (x : M) → Tensor0SSpace 2 I x := fun x ↦
    (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap).comp (A t x)).uncurryLeft
  apply unitAbsBound_to_all q tensor
  intro p
  have hp := hB (⟨t,ht⟩,p) (mem_univ _)
  rw [Real.norm_eq_abs] at hp
  exact hp.trans (le_max_left _ _)

theorem Solution.taylor [I.Boundaryless] {q : SmoothRiemannianMetric I M} {g : ℝ → SmoothRiemannianMetric I M}
    {T : ℝ} (h : Solution q g T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 (T/2), ∀ (x : M) (v : TangentSpace I x),
      |(g t).inner x v v - (q.inner x v v - 2*t*ricciTensor q x v v)| ≤
        C * q.inner x v v * t^2 := by
  let A : Form I M := fun t ↦ (g t).inner
  have hT := h.positive
  have hp : 0 < T/2 := half_pos hT
  let K := Icc 0 (T/2)
  have hK := uniqueDiffOn_Icc hp
  have h0 := left_mem_Icc.mpr hp.le
  have hs : Smooth A K := (metricCLMSection_jointContMDiffOn_of_chartGram_on g _ h.smooth).mono
    (prod_mono (Icc_subset_Ico_right (half_lt_self hT)) (Set.Subset.refl _))
  have hd := hs.diff hK
  obtain ⟨C,hC,hb⟩ := (hd.diff hK).bound isCompact_Icc q
  refine ⟨C,hC,fun t ht x v ↦ ?_⟩
  have hv := ((hs.eval h0 x v).derivWithin (hK _ h0)).symm.trans
    (((h.equation 0 ⟨le_rfl,hT⟩ x v v).mono Icc_subset_Ici_self).derivWithin (hK _ h0))
  have r := remainder (mul_nonneg hC (metric_inner_self_nonneg q x v))
    (fun _ hu ↦ hs.eval hu x v) (fun _ hu ↦ hd.eval hu x v) (fun _ hu ↦ hb _ hu x v) ht
  change |(g t).inner x v v - ((g 0).inner x v v + t * dt K A 0 x v v)| ≤ _ at r
  rw [hv,h.start,show t * (-2 * ricciTensor q x v v) = -(2*t*ricciTensor q x v v) by ring,
    ← sub_eq_add_neg] at r
  exact r

theorem Solution.ricci_bound [I.Boundaryless] {q : SmoothRiemannianMetric I M} {g : ℝ → SmoothRiemannianMetric I M}
    {T : ℝ} (h : Solution q g T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : M) (v : TangentSpace I x),
      ricciTensor q x v v ≤ K * q.inner x v v := by
  let A : Form I M := fun t ↦ (g t).inner
  have hT := h.positive
  have hp : 0 < T/2 := half_pos hT
  let K := Icc 0 (T/2)
  have hK := uniqueDiffOn_Icc hp
  have h0 := left_mem_Icc.mpr hp.le
  have hs : Smooth A K := (metricCLMSection_jointContMDiffOn_of_chartGram_on g _ h.smooth).mono
    (prod_mono (Icc_subset_Ico_right (half_lt_self hT)) (Set.Subset.refl _))
  have hd := hs.diff hK
  obtain ⟨C,hC,hb⟩ := hd.bound isCompact_Icc q
  refine ⟨C/2, by positivity,fun x v ↦ ?_⟩
  have hv := ((hs.eval h0 x v).derivWithin (hK _ h0)).symm.trans
    (((h.equation 0 ⟨le_rfl,hT⟩ x v v).mono Icc_subset_Ici_self).derivWithin (hK _ h0))
  have hneg := (abs_le.mp (hb 0 h0 x v)).1
  rw [hv,h.start] at hneg
  linarith

theorem exists_solution [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    (q : SmoothRiemannianMetric I M) :
    ∃ (T : ℝ) (g : ℝ → SmoothRiemannianMetric I M), Solution q g T := by
  obtain ⟨T,hT,g,hg,hs,he⟩ := RicciFlow.ricci_flow_short_time_existence q
  exact ⟨T,g,hT,hg,hs,he⟩
end Katz.Flow
