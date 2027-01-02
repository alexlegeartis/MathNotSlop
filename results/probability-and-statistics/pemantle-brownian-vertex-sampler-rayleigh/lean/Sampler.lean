import Process
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Probability.ProductMeasure
namespace BrownVertex
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Family (n : ℕ) := Finset (Finset (Fin n))
noncomputable def vertex {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i∈S then 1 else 0
noncomputable def evtx {n : ℕ} (S : Finset (Fin n)) : E n :=
  WithLp.toLp 2 (vertex S)
def poly {n : ℕ} (V : Family n) : Set (Fin n → ℝ) :=
  convexHull ℝ (vertex '' (V : Set (Finset (Fin n))))
def epoly {n : ℕ} (V : Family n) : Set (E n) :=
  convexHull ℝ (evtx '' (V : Set (Finset (Fin n))))
/-- Vertices of the smallest face containing p: those that can have positive weight
in some convex representation of p. -/
noncomputable def active {n : ℕ} (V : Family n) (p : E n) : Family n := by
  classical
  exact V.filter (fun S => ∃ c : Finset (Fin n) → ℝ,
    (∀ T ∈ V, 0 ≤ c T) ∧ (∑ T ∈ V,c T)=1 ∧
    (∑ T ∈ V,c T • evtx T)=p ∧ 0 < c S)
noncomputable def faceDir {n : ℕ} (V : Family n) (p : E n) : Submodule ℝ (E n) :=
  Submodule.span ℝ ((fun S => evtx S-p) '' (active V p : Set (Finset (Fin n))))
noncomputable def faceRegion {n : ℕ} (V : Family n) (p : E n) : Set (E n) :=
  intrinsicInterior ℝ (epoly (active V p))
/-- One independent n-dimensional standard Brownian path from the origin. -/
structure AmbientBM (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  path : NNReal → Ω → E n
  coords : ∀ i, IsBrownianReal (fun t ω => path t ω i) μ
  indep : iIndepFun (fun (i : Fin n) (ω : Ω) (t : NNReal) => path t ω i) μ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (G : AmbientBM n Ω)
noncomputable def facePath (V : Family n) (p : E n) (t : NNReal) (ω : Ω) : E n :=
  p + ((faceDir V p).orthogonalProjectionOnto (G.path t ω) : E n)
noncomputable def faceTime (V : Family n) (p : E n) (ω : Ω) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ facePath G V p (Real.toNNReal t) ω ∉ faceRegion V p}
/-- Run until the boundary of the current intrinsic face; vertices are absorbing. -/
noncomputable def oneStage (V : Family n) (p : E n) (ω : Ω) : E n :=
  if (active V p).card ≤ 1 then p
  else facePath G V p (Real.toNNReal (faceTime G V p ω)) ω
noncomputable def stages (V : Family n) (p : E n) (ω : ℕ → Ω) : ℕ → E n
  | 0 => p
  | k+1 => oneStage G V (stages V p ω k) (ω k)
noncomputable def output (V : Family n) (z : Fin n → ℝ) : Measure (E n) :=
  (Measure.infinitePi (fun _ : ℕ => G.μ)).map (fun ω => stages G V (WithLp.toLp 2 z) ω (n+1))
noncomputable def mass (V : Family n) (z : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (output G V z).real {evtx S}
lemma mass_nonneg (V : Family n) (z : Fin n → ℝ) (S : Finset (Fin n)) :
    0 ≤ mass G V z S := ENNReal.toReal_nonneg
def relabel {n : ℕ} (f : Fin n → Fin n) (V : Family n) : Family n :=
  V.image (fun S => S.image f)
/-- Exactly the basic probability and first-moment identities of the above finite
face-absorption procedure, together with coordinate-permutation equivariance.
These are generic facts of Brownian motion in polytopes, independent of the particular base family. -/
structure SamplerFacts : Prop where
  norm : ∀ V z, z ∈ poly V → ∑ S ∈ V, mass G V z S = 1
  marg : ∀ V z, z ∈ poly V → ∀ i,
    ∑ S ∈ V, (if i ∈ S then mass G V z S else 0) = z i
  measurable_mass : ∀ V S, Measurable (fun z => mass G V z S)
  equiv : ∀ V f, Function.Injective f → relabel f V = V → ∀ z, z ∈ poly V →
    ∀ z', z' ∘ f = z → ∀ S ∈ V, mass G V z' (S.image f) = mass G V z S
def sqDist {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, (x i - y i)^2
def affineChart {n : ℕ} (c : Pt → Fin n → ℝ) : Prop :=
  (∀ p q, sqDist (c p) (c q) =
      (rr p-rr q)^2 + (xx p-xx q)^2 + (yy p-yy q)^2) ∧
  (∀ (p q : Pt) (a : ℝ), c (a • p + (1-a) • q) = a • c p + (1-a) • c q)
/-- Generic strong Markov property in an isometric affine chart covering the polytope.
An open domain in the chart is in the relative interior because its image lies in the polytope.
At the first exit from the domain, continue the same face-absorption procedure. -/
def ChartRestart {Ω' : Type*} [MeasurableSpace Ω'] (M : BrownianFamily Ω') : Prop :=
  ∀ (V : Family n) (c : Pt → Fin n → ℝ), affineChart c → poly V ⊆ Set.range c →
    ∀ p S, IsOpen S → IsCompact (closure S) → p ∈ S →
      (∀ z ∈ closure S, c z ∈ poly V) → ∀ T ∈ V,
      (∫ z, mass G V (c z) T ∂exitLaw M p S) = mass G V (c p) T
lemma bary_mem (V : Family n) (hv : V.Nonempty) :
    (fun i => (∑ S ∈ V, vertex S i)/(V.card:ℝ)) ∈ poly V := by
  have H := (convex_convexHull ℝ (vertex '' (V : Set (Finset (Fin n))))).sum_mem
    (t:=V) (w:=fun _ => 1/(V.card:ℝ)) (z:=vertex) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul]; field_simp [Nat.ne_of_gt hv.card_pos])
    (fun S hs => subset_convexHull ℝ _ ⟨S,hs,rfl⟩)
  have E : (∑ S ∈ V, (1/(V.card:ℝ)) • vertex S) =
      fun i => (∑ S ∈ V,vertex S i)/(V.card:ℝ) := by
    funext i
    rw [Finset.sum_apply]
    change (∑ S ∈ V, (1/(V.card:ℝ))*vertex S i) =
      (∑ S ∈ V,vertex S i)/(V.card:ℝ)
    rw [← Finset.mul_sum]
    ring

  rw [← E]
  exact H
end BrownVertex
