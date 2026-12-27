module

public import Weiss.Dynamics

/-!
# The mild solution and invariance

The convolution is an H-valued L² random variable for each time. Each
coordinate is a Wiener integral against the same cylindrical noise. The
initial law is arbitrary and independent of the driving noise.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped lp InnerProductSpace

namespace Weiss

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

def put (i : ℕ) : ℝ →L[ℝ] H := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 i

def putIso (P : Measure Ω) (i : ℕ) : Lp ℝ 2 P →ₗᵢ[ℝ] Lp H 2 P where
  toLinearMap := ((put i).compLpL 2 P).toLinearMap
  norm_map' f := by
    have hi : Isometry (put i) := AddMonoidHomClass.isometry_of_norm (put i)
      (fun x => lp.norm_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) i x)
    exact ContinuousLinearMap.norm_compLp_of_isometry hi f

lemma put_ae (i : ℕ) (f : Lp ℝ 2 P) :
    ⇑(putIso P i f) =ᵐ[P] fun ω => (put i) (f ω) := (put i).coeFn_compLpL f

lemma orthogonal_put (P : Measure Ω) :
    OrthogonalFamily ℝ (fun _ : ℕ => Lp ℝ 2 P) (putIso P) := by
  intro i j hij f g
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [put_ae i f, put_ae j g] with ω hf hg
  rw [hf, hg]
  change inner ℝ (lp.single 2 i (f ω) : H) (lp.single 2 j (g ω)) = 0
  rw [lp.inner_single_left, lp.single_apply_ne _ _ _ hij, inner_zero_right]

lemma coord_put (i j : ℕ) (f : Lp ℝ 2 P) :
    (coord i).compLpL 2 P (putIso P j f) = if j = i then f else 0 := by
  apply Lp.ext
  filter_upwards [(coord i).coeFn_compLpL (putIso P j f), put_ae j f, Lp.coeFn_zero ℝ 2 P]
    with ω he hf hz
  rw [he, hf]
  change (lp.single 2 j (f ω) : H) i = _
  by_cases hij : j = i
  · subst j
    rw [lp.single_apply_self, ite_eq_left rfl]
  · rw [lp.single_apply_ne _ _ _ (Ne.symm hij), ite_eq_right hij]
    exact hz.symm

/-- This is the coordinate definition of the stochastic convolution.
See `row_adjoint` for its identification with the semigroup and the noise. -/
def Mild (W : Isonormal K P) (Y : ℝ → Lp H 2 P) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i, (coord i).compLpL 2 P (Y t) = W.W (kernel t i)

theorem mild_exists (W : Isonormal K P) : ∃ Y, Mild W Y := by
  let f := fun t i => W.W (kernel t i)
  refine ⟨fun t => ∑' i, putIso P i (f t i), ?_⟩
  intro t ht i
  have hs : Summable (fun j => putIso P j (f t j)) := by
    rw [(orthogonal_put P).summable_iff_norm_sq_summable]
    simpa only [f, LinearIsometry.norm_map] using kernel_summable t ht
  refine (hs.hasSum.mapL ((coord i).compLpL 2 P)).unique ?_
  exact (hasSum_ite_eq i (f t i)).congr_fun fun j => by rw [coord_put]; split <;> simp_all only

theorem finite_time :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ W : Isonormal K P, ∃ Y, Mild W Y := by
  obtain ⟨Ω, m, P, hP, ⟨W⟩⟩ := isonormal_exists K
  exact ⟨Ω, m, P, hP, W, mild_exists W⟩

/-- Mehler evolution, starting from an independent draw with law μ. -/
def evolve (μ : Measure H) (Y : ℝ → Lp H 2 P) (t : ℝ) : Measure H :=
  (μ.prod P).map (fun p => S t p.1 + Y t p.2)

/-- Invariance means equality of the actual H-valued probability laws. -/
def Invariant (μ : Measure H) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω,
    IsProbabilityMeasure P ∧ ∃ (W : Isonormal K P) (Y : ℝ → Lp H 2 P),
    Mild W Y ∧ ∀ t : ℝ, 0 ≤ t → evolve μ Y t = μ

lemma transition_cf [IsProbabilityMeasure P] (μ : Measure H) [IsProbabilityMeasure μ]
    (W : Isonormal K P) {Y : ℝ → Lp H 2 P} (h : Mild W Y)
    (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (r : ℝ) :
    charFun ((evolve μ Y t).map (coord i)) r =
      charFun (μ.map (coord i ∘ S t)) r * gaussCF (‖kernel t i‖^2) r := by
  let f := coord i ∘ S t
  let g := coord i ∘ ⇑(Y t)
  have mf : Measurable f := (coord i).measurable.comp (S t).measurable
  have my : Measurable ⇑(Y t) := (Lp.stronglyMeasurable (Y t)).measurable
  have mg : Measurable g := (coord i).measurable.comp my
  have hf : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  have hg : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).2 inferInstance
  have he : (evolve μ Y t).map (coord i) =
      ((μ.map f).prod (P.map g)).map (fun p => p.1 + p.2) := by
    rw [evolve, Measure.map_map (coord i).measurable (by fun_prop),
      Measure.map_prod_map μ P mf mg, Measure.map_map (by fun_prop) (mf.prodMap mg)]
    congr 1
  have hy : P.map g = P.map (W.W (kernel t i)) := by
    rw [← h t ht i]
    exact Measure.map_congr ((coord i).coeFn_compLpL (Y t)).symm
  rw [he, charFun_map_add_prod_eq_mul, Pi.mul_apply, hy, W.law]

end Weiss
