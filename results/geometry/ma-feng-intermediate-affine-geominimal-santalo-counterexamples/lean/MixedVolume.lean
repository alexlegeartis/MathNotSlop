import Curvature
import Scaling
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset Polynomial
open scoped Topology BigOperators

def RotationalInvariant {d : ℕ} (μ : Measure (sphere d)) : Prop :=
  ∀ φ : sphere d→sphere d, Function.Bijective φ →
    (∀ u v,dot (φ u).1 (φ v).1=dot u.1 v.1) → MeasurePreserving φ μ μ
def StandardSphereExistence : Prop :=
  ∀ d,∃ μ : Measure (sphere d), IsProbabilityMeasure μ ∧ SphericalProbability d μ ∧ RotationalInvariant μ

def κ (d : ℕ) : ℝ := (volume (K d 0)).toReal
theorem κ_pos (d : ℕ) : 0<κ d := by
  have hf : volume (K d 0)<⊤ := (K_compact (d:=d) (e:=0) (by norm_num)).measure_lt_top
  have hp : 0<volume (K d 0) := Measure.measure_pos_of_nonempty_interior _ ⟨0,K_originInterior (by norm_num : |(0:ℝ)|<1/3)⟩
  exact ENNReal.toReal_pos hp.ne' hf.ne

-- Genuine polarized Euclidean volume. The alternating finite-difference
-- formula recovers mixed volume (including repeated arguments). Empty sum
-- means the singleton origin, whose volume is zero.
def minkSum {d : ℕ} (B : Fin (d+2)→Set (V d)) (I : Finset (Fin (d+2))) : Set (V d) :=
  {x|∃ v : Fin (d+2)→V d,(∀j∈I,v j∈B j) ∧ x=∑ j∈I,v j}
def MV {d : ℕ} (B : Fin (d+2)→Set (V d)) : ℝ :=
  (∑ I : Finset (Fin (d+2)), (-1:ℝ)^(d+2-I.card)*(volume (minkSum B I)).toReal)/((d+2).factorial:ℝ)
def mixedAreaMV {d : ℕ} (k : ℕ) (S Q : Set (V d)) : ℝ :=
  MV (fun j : Fin (d+2)=>if j.val<k then S else if j.val<d+1 then K d 0 else Q)
def Wgeom {d : ℕ} (k : ℕ) (S : Set (V d)) : ℝ := mixedAreaMV k S S

-- Exact coordinate certificate for a smooth positive support tensor. The
-- second derivative is on actual unit-speed great circles. Positive
-- definitive curvature and smoothness imply the classical C²_+ boundary
-- characterization (Schneider 2.5), not an extra inequality hypothesis.
structure SmoothModel {d : ℕ} (S : Set (V d)) (H : sphere d→ℝ)
    (Q : sphere d→V d→V d→ℝ) : Prop where
  body : ConvexBody S
  support : IsSupportOf S H
  smooth : ∃ h : V d→ℝ, ContDiff ℝ ⊤ h ∧ ∀ u:sphere d,H u=h u.1
  symm : ∀u w z,Q u w z=Q u z w
  add : ∀u w z y,Q u w (z+y)=Q u w z+Q u w y
  smul : ∀u w z a,Q u w (a•z)=a*Q u w z
  positive : ∀u w,dot u.1 w=0→0<norm2 w→0<Q u w w
  arc : ∀u w : sphere d, ∀ h:dot u.1 w.1=0,
    deriv (deriv (fun t=>H (arcU u w h t))) 0+H u=Q u w.1 w.1

def modelDet {d : ℕ} (Q : sphere d→V d→V d→ℝ) (u : sphere d) (t : TangentFrame u) : ℝ[X] :=
  Matrix.det (fun j l : Fin (d+1)=>(if j=l then 1 else 0)+C (Q u (t.vec j) (t.vec l))*Polynomial.X)
def DensityCertificate {d : ℕ} (Q : sphere d→V d→V d→ℝ) (k : ℕ) (D : sphere d→ℝ) : Prop :=
  ∀ u (t : TangentFrame u), (modelDet Q u t).coeff k/((d+1).choose k:ℝ)=D u

-- Exact standard mixed-area formula as an explicit typed classical input.
-- It relates the actual polarized volume above to any smooth support with
-- positive Hessian on the sphere and its elementary-symmetric density.
-- This is Schneider, Convex Bodies, Sections 2.5 and 5.1/5.5; also the
-- mixed-area definition of Ma–Feng (2015) before Eq.2.3.
def MixedAreaFormula : Prop :=
  ∀ d (μ : Measure (sphere d)), IsProbabilityMeasure μ → RotationalInvariant μ →
    ∀ (S : Set (V d)) (H : sphere d→ℝ) (Q : sphere d→V d→V d→ℝ),
    SmoothModel S H Q → ∀ k≤d+1, ∀ D : sphere d→ℝ, DensityCertificate Q k D →
    ∀ (L : Set (V d)) (J : sphere d→ℝ), ConvexBody L → IsSupportOf L J →
    mixedAreaMV k S L=κ d*E μ (fun u=>J u*D u)

theorem Wgeom_ident (area : MixedAreaFormula) {d : ℕ} {μ : Measure (sphere d)}
    [IsProbabilityMeasure μ] (inv : RotationalInvariant μ)
    {S : Set (V d)} {H : sphere d→ℝ} {Q : sphere d→V d→V d→ℝ}
    (model : SmoothModel S H Q) {k : ℕ} (hk : k≤d+1) {D : sphere d→ℝ}
    (cert : DensityCertificate Q k D) :
    Wgeom k S=rawW μ (κ d) H D :=
  area d μ inferInstance inv S H Q model k hk D cert S H model.body model.support

-- The polar is the actual dot-product polar; its radial function is 1/h.
def Polar {d : ℕ} (S : Set (V d)) : Set (V d) := {y|∀x∈S,dot y x≤1}
theorem polar_radial {d : ℕ} {S : Set (V d)} {H : sphere d→ℝ} (h : IsSupportOf S H)
    (u : sphere d) (hu : 0<H u) {r : ℝ} (hr : 0≤r) :
    r•u.1∈Polar S ↔ r≤1/H u := by
  constructor
  · intro hm
    obtain ⟨x,hx,he⟩ := (h u).2
    have hh := hm x hx
    rw [dot_comm (r•u.1) x,dot_smul,dot_comm x u.1,he] at hh
    exact (le_div_iff₀ hu).2 hh
  · intro hh x hx
    rw [dot_comm (r•u.1) x,dot_smul,dot_comm x u.1]
    exact (mul_le_mul_of_nonneg_left ((h u).1 x hx) hr).trans ((le_div_iff₀ hu).1 hh)

theorem harmonic_model {d : ℕ} {e : ℝ} (he : |e|<1/3) :
    SmoothModel (K d e) (supp e) (tensorBil e) := by
  refine ⟨K_body he,IsSupport he,⟨fun x=>1+e*f0 x,smooth_supp_extension d e,fun _=>rfl⟩,
    tensorBil_symm e,tensorBil_add e,tensorBil_smul e,?_,?_⟩
  · intro u w _ hw; rw [tensorBil_self]; exact tensor_pos he u hw
  · intro u w hw; rw [tensorBil_self]; exact support_curvature_along_unit e u w hw

theorem harmonic_det {d : ℕ} (e : ℝ) (u : sphere d) (t : TangentFrame u) :
    modelDet (tensorBil e) u t=HessianDet t e := by
  unfold modelDet HessianDet
  congr 1; funext j l; rw [tensorBil_frame]
theorem harmonic_density (sy : SylvesterRankTwo) (d k : ℕ) (hk : k<d+1) (e : ℝ) :
    DensityCertificate (tensorBil (d:=d) e) k (F (d+1) k f g e) := by
  intro u t
  rw [harmonic_det]
  exact all_curvature_indices sy e k hk u t

def tTensor {d : ℕ} (_ : sphere d) (w z : V d) := dot w z
theorem translated_model {d : ℕ} {e : ℝ} (he : |e|<1) : SmoothModel (tK d e) (tH e) tTensor := by
  refine ⟨tK_body he,tK_support e,⟨fun x=>1+e*x 0,smooth_tH_extension d e,fun _=>rfl⟩,?_,?_,?_,?_,?_⟩
  · intro _ w z; exact dot_comm _ _
  · intro _ w z y; exact dot_add _ _ _
  · intro _ w z a; exact dot_smul _ _ _
  · intro _ w _ hw; change 0<dot w w; rwa [dot_self]
  · intro u w hw
    rw [translated_curvature_along_unit e u w hw]
    unfold tTensor; rw [dot_self,w.2]

theorem translated_model_det {d : ℕ} (u : sphere d) (t : TangentFrame u) :
    modelDet tTensor u t=translatedDet d := by
  unfold modelDet translatedDet tTensor
  congr 1; funext j l
  rw [t.orth]
  by_cases hh : j=l <;> simp [hh]
theorem translated_model_density (d k : ℕ) (hk : k≤d+1) :
    DensityCertificate (tTensor (d:=d)) k (fun _=>1) := by
  intro u t
  rw [translated_model_det]
  exact translated_density d k hk

theorem F_cont {d : ℕ} (N k : ℕ) (e : ℝ) : Continuous (F N k (f (d:=d)) g e) := by
  change Continuous (fun x : sphere d => (1-e*f x)^k-c1 N k*e*f x*(1-e*f x)^(k-1)+c2 N k*e^2*(g x-1)*(1-e*f x)^(k-2))
  have hf := f_cont d
  have hg := g_cont d
  fun_prop

#print axioms MF.κ_pos
#print axioms MF.Wgeom_ident
#print axioms MF.polar_radial
#print axioms MF.harmonic_model
#print axioms MF.harmonic_density
#print axioms MF.translated_model_density
#print axioms MF.F_cont
