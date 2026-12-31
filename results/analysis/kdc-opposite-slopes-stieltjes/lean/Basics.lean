import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology Interval
namespace KDC

structure Data where
  a : ℝ
  b : ℝ
  s : ℝ
  hab : a < b
  hs : 0 < s
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  carried : ∀ᵐ x ∂ν, x ∈ Icc a b
  mass_pos : 0 < ν.real univ

instance (P : Data) : IsFiniteMeasure P.ν := P.finite

def I (P : Data) : Set ℝ := Icc P.a P.b

def ell (P : Data) : ℝ := P.b-P.a
noncomputable def mid (P : Data) : ℝ := (P.a+P.b)/2
noncomputable def M (P : Data) : ℝ := P.ν.real univ
noncomputable def lam (P : Data) : Measure ℝ := volume.restrict (I P)

theorem ell_pos (P : Data) : 0<ell P := sub_pos.mpr P.hab
theorem M_pos (P : Data) : 0<M P := P.mass_pos
theorem I_nonempty (P : Data) : (I P).Nonempty := nonempty_Icc.mpr P.hab.le
theorem I_compact (P : Data) : IsCompact (I P) := isCompact_Icc
theorem I_convex (P : Data) : Convex ℝ (I P) := convex_Icc _ _
theorem I_unique (P : Data) : UniqueDiffOn ℝ (I P) := uniqueDiffOn_Icc P.hab
theorem I_a (P : Data) : P.a∈I P := left_mem_Icc.mpr P.hab.le
theorem I_b (P : Data) : P.b∈I P := right_mem_Icc.mpr P.hab.le
theorem I_carried (P : Data) : ∀ᵐ x ∂P.ν,x∈I P := P.carried

instance (P : Data) : IsFiniteMeasure (lam P) := by
  unfold lam I
  infer_instance

theorem lam_carried (P : Data) : ∀ᵐ x ∂lam P,x∈I P :=
  ae_restrict_mem measurableSet_Icc
theorem lam_mass (P : Data) : (lam P).real univ = ell P := by
  simp [lam,I,Measure.real,Real.volume_Icc,ell,P.hab.le]

def clip (a b x : ℝ) : ℝ := max a (min b x)
theorem clip_mem {a b : ℝ} (hab : a≤b) (x : ℝ) : clip a b x ∈ Icc a b := by
  unfold clip
  exact ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
theorem clip_eq {a b x : ℝ} (hx : x∈Icc a b) : clip a b x=x := by
  simp [clip,min_eq_right hx.2,max_eq_right hx.1]
theorem clip_mono (a b : ℝ) : Monotone (clip a b) := fun _ _ h => max_le_max_left _ (min_le_min_left _ h)
theorem clip_continuous (a b : ℝ) : Continuous (clip a b) := by
  unfold clip
  fun_prop

theorem carried_continuous_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hab : a≤b) (hμ : ∀ᵐ x ∂μ, x∈Icc a b) {f : ℝ→ℝ}
    (hf : ContinuousOn f (Icc a b)) : Integrable f μ := by
  let g : ℝ→ℝ := fun x => f (clip a b x)
  have hg : Continuous g := hf.comp_continuous (clip_continuous _ _) fun x=>clip_mem hab x
  have he : f =ᵐ[μ] g := hμ.mono fun x hx=>by simp [g,clip_eq hx]
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.norm
  have hbound : ∀ᵐ x' ∂μ, ‖g x'‖≤‖f x‖ := ae_of_all _ fun x'=>hmax (clip_mem hab x')
  exact (Integrable.of_bound hg.aestronglyMeasurable _ hbound).congr he.symm

theorem carried_integral_congr {μ : Measure ℝ} {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ,x∈Icc a b) {f g : ℝ→ℝ}
    (h : ∀ x∈Icc a b,f x=g x) : ∫ x,f x ∂μ = ∫ x,g x ∂μ :=
  integral_congr_ae (hμ.mono fun x hx=>h x hx)

theorem carried_integral_nonneg {μ : Measure ℝ} {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ,x∈Icc a b) {f : ℝ→ℝ}
    (h : ∀ x∈Icc a b,0≤f x) : 0≤∫ x,f x ∂μ :=
  integral_nonneg_of_ae (hμ.mono fun x hx=>h x hx)

theorem integral_const_mass {μ : Measure ℝ} (c : ℝ) :
    ∫ _ : ℝ,c ∂μ = μ.real univ*c := by simp [Measure.real,integral_const,smul_eq_mul]

theorem carried_integral_le_const {μ : Measure ℝ} [IsFiniteMeasure μ] {a b c : ℝ}
    (hμ : ∀ᵐ x ∂μ,x∈Icc a b) {f : ℝ→ℝ} (hi : Integrable f μ)
    (h : ∀ x∈Icc a b,f x≤c) : (∫ x,f x ∂μ)≤μ.real univ*c := by
  rw [← integral_const_mass c]
  exact integral_mono_ae hi (integrable_const _) (hμ.mono fun x hx=>h x hx)

theorem carried_const_le_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {a b c : ℝ}
    (hμ : ∀ᵐ x ∂μ,x∈Icc a b) {f : ℝ→ℝ} (hi : Integrable f μ)
    (h : ∀ x∈Icc a b,c≤f x) : μ.real univ*c≤(∫ x,f x ∂μ) := by
  rw [← integral_const_mass c]
  exact integral_mono_ae (integrable_const _) hi (hμ.mono fun x hx=>h x hx)

noncomputable def hfun (P : Data) (t : ℝ) : ℝ :=
  ((t-P.a)^2+(P.b-t)^2)/(2*ell P)

noncomputable def D (P : Data) (f : ℝ→ℝ) : ℝ :=
  (∫ x,f x ∂P.ν) - M P/ell P*(∫ x,f x ∂lam P)
noncomputable def U (P : Data) (f : ℝ→ℝ) : ℝ :=
  ∫ x,(x-mid P)*derivWithin f (I P) x ∂P.ν
noncomputable def lower (P : Data) : ℝ :=
  -P.s*(∫ x,hfun P x ∂P.ν)
noncomputable def H (P : Data) (z : ℝ) : ℝ :=
  P.s*((∫ x,|x-z| ∂P.ν)-M P*hfun P z)

def Admissible (P : Data) (f : ℝ→ℝ) : Prop :=
  ConvexOn ℝ (I P) f ∧ DifferentiableOn ℝ f (I P) ∧
  derivWithin f (I P) P.a = -P.s ∧ derivWithin f (I P) P.b=P.s

def SmoothAdmissible (P : Data) (f : ℝ→ℝ) : Prop :=
  Admissible P f ∧ ContDiffOn ℝ ⊤ f (I P)

theorem abs_average (P : Data) {z : ℝ} (hz : z∈I P) :
    (∫ x,|x-z| ∂lam P)=ell P*hfun P z := by
  change z∈Icc P.a P.b at hz
  have hab := P.hab
  have hi₁ : IntervalIntegrable (fun x:ℝ=>|x-z|) volume P.a z := by
    exact (by fun_prop : Continuous (fun x:ℝ=>|x-z|)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun x:ℝ=>|x-z|) volume z P.b := by
    exact (by fun_prop : Continuous (fun x:ℝ=>|x-z|)).intervalIntegrable _ _
  have h1 : (∫ x in P.a..z,|x-z|)=(z-P.a)^2/2 := by
    have he : (∫ x in P.a..z,|x-z|) = ∫ x in P.a..z,z-x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hz.1] at hx
      change |x-z|=z-x
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      ring
    rw [he]
    change (∫ x in P.a..z, z-id x)=_
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
    simp [integral_id,smul_eq_mul]
    ring
  have h2 : (∫ x in z..P.b,|x-z|)=(P.b-z)^2/2 := by
    have he : (∫ x in z..P.b,|x-z|) = ∫ x in z..P.b,x-z := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hz.2] at hx
      exact abs_of_nonneg (sub_nonneg.mpr hx.1)
    rw [he]
    change (∫ x in z..P.b, id x-z)=_
    rw [intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    simp [integral_id,smul_eq_mul]
    ring
  unfold lam I
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,h1,h2]
  unfold hfun
  field_simp [ne_of_gt (ell_pos P)]

end KDC
