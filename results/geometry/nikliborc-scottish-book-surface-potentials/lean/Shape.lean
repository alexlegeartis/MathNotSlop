import Base
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace NP
open Set Metric MeasureTheory Real Filter
open scoped InnerProductSpace Topology

def ellForm (c : V) (a b d : ℝ) (x : V) : ℝ :=
  ((x 0-c 0)/a)^2 + ((x 1-c 1)/b)^2 + ((x 2-c 2)/d)^2
def ellipsoid (c : V) (a b d : ℝ) : Set V := {x | ellForm c a b d x ≤ 1}
def rawNormal (c : V) (a b d : ℝ) (x : V) : V :=
  xyz ((x 0-c 0)/a^2) ((x 1-c 1)/b^2) ((x 2-c 2)/d^2)
def ellNormal (c : V) (a b d : ℝ) (x : V) : V :=
  ‖rawNormal c a b d x‖⁻¹ • rawNormal c a b d x

/-- Elementary differential geometry of an arbitrary ellipsoid, obtained
   from the regular strictly convex quadratic defining function and the
   derivative of its normalized gradient. Curvatures use the outward-positive
   convention. No potential-theoretic information is included. -/
def EllipsoidGeometry : Prop :=
  ∀ (c : V) (a b d : ℝ), 0 < a → 0 < b → 0 < d →
    GoodBody (ellipsoid c a b d) ∧ NormalData (ellipsoid c a b d) (ellNormal c a b d) ∧
    frontier (ellipsoid c a b d) = {x | ellForm c a b d x = 1} ∧
    ellNormal c a b d (c + d • north) = north ∧
    divergence (ellNormal c a b d) (c + d • north) = d/a^2 + d/b^2

/-- Local area formula for a smooth compact surface. The measure is finite,
    each open patch through a surface point has positive area, and the
    kernel 1/|q-x| is integrable (including when q lies on the surface). -/
def SurfaceAreaFacts : Prop :=
  ∀ K : Set V, GoodBody K →
    IsFiniteMeasure (area K) ∧
    (∀ p ∈ frontier K, ∀ O : Set V, IsOpen O → p ∈ O → 0 < area K O) ∧
    ∀ q : V, Integrable (fun x => (dist q x)⁻¹) (area K)

/-- The weighted first variation of area, including local normal graph
    deformations of compact uniformly convex smooth surfaces. For a smooth
    nonnegative velocity φ, the domains are nested with the original for
    positive time and points where φ vanishes are fixed. The weight need
    only be smooth in an open neighborhood of the compact support of φ;
    the rest of the surface is unchanged, so integrability there suffices. -/
def LocalFirstVariation : Prop :=
  ∀ (K : Set V) (N : V → V) (φ w : V → ℝ) (O : Set V),
    GoodBody K → NormalData K N →
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
    IsOpen O → tsupport φ ⊆ O → ContDiffOn ℝ (⊤ : ℕ∞) w O →
    Integrable w (area K) →
    Integrable (fun x => φ x * (w x * divergence N x + fderiv ℝ w x (N x))) (area K) ∧
    ∃ ε > 0, ∃ M : ℝ → Set V, M 0 = K ∧
      (∀ t, |t| < ε → GoodBody (M t) ∧
        (∀ x ∈ frontier K, φ x = 0 → x ∈ frontier (M t))) ∧
      (∀ t, 0 ≤ t → t < ε → K ⊆ M t) ∧
      HasDerivAt (fun t => ∫ x, w x ∂area (M t))
        (∫ x, φ x * (w x * divergence N x + fderiv ℝ w x (N x)) ∂area K) 0

def dilate (s : ℝ) (K : Set V) : Set V := (fun x : V => s • x) '' K
/-- Homothetic transport of positively curved smooth bodies, and the
   change-of-variables identity for the homogeneous kernel of degree -1
   on a surface of dimension two. -/
def ScaleSurface : Prop :=
  ∀ (K : Set V) (s : ℝ), GoodBody K → 0 < s →
    GoodBody (dilate s K) ∧ Fsurf (dilate s K) = s * Fsurf K

def weight (x : V) : ℝ := ‖x‖⁻¹
theorem Fsurf_eq (K : Set V) : Fsurf K = ∫ x, weight x ∂area K := by
  simp [Fsurf,potential,weight,dist_zero_left]

theorem weight_smooth_at {x : V} (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) weight x := by
  have hn := contDiffAt_norm ℝ (n := (⊤ : ℕ∞)) hx
  exact hn.inv (norm_ne_zero_iff.mpr hx)

theorem weight_smooth : ContDiffOn ℝ (⊤ : ℕ∞) weight ({0}ᶜ : Set V) := by
  intro x hx
  apply (weight_smooth_at ?_).contDiffWithinAt
  simpa using hx

def coeff (N : V → V) (x : V) : ℝ :=
  weight x * divergence N x + fderiv ℝ weight x (N x)

theorem coeff_cont_at {K : Set V} {N : V → V} (hn : NormalData K N)
    {p : V} (hp : p ∈ frontier K) (hp0 : p ≠ 0) : ContinuousAt (coeff N) p := by
  obtain ⟨O,hO,hsub,hN,_⟩ := hn.2
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) N p := hN.contDiffAt (hO.mem_nhds (hsub hp))
  have hs' := hs.continuousAt_fderiv (by simp)
  have ci (i : Fin 3) : ContinuousAt (fun x : V => (fderiv ℝ N x (e i)) i) p := by
    have hh : ContinuousAt (fun x : V => fderiv ℝ N x (e i)) p :=
      hs'.clm_apply continuousAt_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hh
  have hc : ContinuousAt (divergence N) p := by
    unfold divergence
    simp only [Fin.sum_univ_three]
    exact ((ci 0).add (ci 1)).add (ci 2)
  have hw := weight_smooth_at hp0
  exact (hw.continuousAt.mul hc).add
    ((hw.continuousAt_fderiv (by simp)).clm_apply hs.continuousAt)

def top : V := xyz 0 0 2
theorem top_eq : top = north + (1 : ℝ) • north := by
  apply ext3 <;> norm_num [top,north]
theorem norm_top : ‖top‖ = 2 := by
  rw [top,norm_xyz]
  convert Real.sqrt_sq_eq_abs (2:ℝ) using 1 <;> norm_num
theorem top_ne_zero : top ≠ 0 := by
  intro h; have h' := congrArg norm h; simp [norm_top] at h'

theorem top_weight_deriv : fderiv ℝ weight top north = -1/4 := by
  have hd := (weight_smooth_at top_ne_zero).differentiableAt (by simp)
  rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
  have h : HasDerivAt (fun t : ℝ => (2+t)⁻¹) (-1/4) 0 := by
    have hl : HasDerivAt (fun t : ℝ => 2+t) 1 0 := by
      exact (hasDerivAt_id' (0:ℝ)).const_add 2
    have h' := hl.inv (by norm_num : (2+(0:ℝ)) ≠ 0)
    change HasDerivAt (fun t : ℝ => (2+t)⁻¹) (-1 / (2+0:ℝ)^2) 0 at h'
    norm_num at h'
    simpa only [neg_div] using h'
  have he : (fun t : ℝ => weight (top+t • north)) =ᶠ[𝓝 0] (fun t : ℝ => (2+t)⁻¹) := by
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 2+t := by
      have hc : ContinuousAt (fun t : ℝ => 2+t) 0 := by fun_prop
      exact hc.eventually (eventually_gt_nhds (show (0:ℝ) < (2+0:ℝ) by norm_num))
    filter_upwards [hpos] with t ht
    have ht' : top+t • north = (2+t) • north := by
      apply ext3 <;> simp [top,north] <;> ring
    simp [weight,ht',norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  exact (h.congr_of_eventuallyEq he).deriv

end NP
