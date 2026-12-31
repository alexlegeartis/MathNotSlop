import HarmonicCoordinates
import IntegralForm
open scoped BigOperators Real InnerProductSpace
open Set Function
namespace Bacher
noncomputable section

/-- Restrictions of actual homogeneous harmonic polynomials to the actual sphere. -/
def HarmonicDegree (m l : ℕ) (f : BB m) : Prop :=
  ∃p : MvPolynomial (Coord m) ℝ,HarmonicPolynomial l p ∧
    ∀x : Sph m,f.1 x=MvPolynomial.eval (coordinates x.1) p

/-- The classical finite orthonormal basis fact (ABR, HFT Ch.5) is an
explicit imported mathematical input; it does not assert any equality
between different radial spectra. -/
structure HarmonicBasis (m l : ℕ) where
  dim : ℕ
  vec : Fin dim→BB m
  orthonormal : ∀ i j,bbPair (vec i) (vec j)=if i=j then 1 else 0
  span_iff : ∀f : BB m,HarmonicDegree m l f ↔ ∃q : Fin dim→ℝ,f=∑i,q i•vec i

def HarmonicInvariant (m l : ℕ) : Prop :=
  ∀(L : Space m≃ₗᵢ[ℝ]Space m) (f : BB m),HarmonicDegree m l f→HarmonicDegree m l (bbOrthogonal L f)

theorem bbPair_sum_left {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι→BB m) (g : BB m) :
    bbPair (∑i ∈ s,f i) g=∑i ∈ s,bbPair (f i) g := by
  change integralForm m (∑i ∈ s,f i) g=∑i ∈ s,integralForm m (f i) g
  simp only [map_sum,LinearMap.sum_apply]
theorem bbPair_sum_right {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι→BB m) (g : BB m) :
    bbPair g (∑i ∈ s,f i)=∑i ∈ s,bbPair g (f i) := by
  change integralForm m g (∑i ∈ s,f i)=∑i ∈ s,integralForm m g (f i)
  exact map_sum _ _ _

def harmonicProj {m l : ℕ} (B : HarmonicBasis m l) : BB m→ₗ[ℝ]BB m where
  toFun := fun f=>∑i,bbPair f (B.vec i)•B.vec i
  map_add' f g := by
    simp only [bbPair_add_left,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [bbPair_smul_left,RingHom.id_apply,smul_smul,Finset.smul_sum,smul_eq_mul]

theorem proj_mem {m l : ℕ} (B : HarmonicBasis m l) (f : BB m) :
    HarmonicDegree m l (harmonicProj B f) :=
  (B.span_iff _).2 ⟨fun i=>bbPair f (B.vec i),rfl⟩

theorem basis_mem {m l : ℕ} (B : HarmonicBasis m l) (j : Fin B.dim) :
    HarmonicDegree m l (B.vec j) := by
  apply (B.span_iff _).2
  refine ⟨fun i=>if i=j then 1 else 0,?_⟩
  classical
  simp [ite_smul,Finset.sum_ite_eq']

theorem basis_coeff {m l : ℕ} (B : HarmonicBasis m l) (q : Fin B.dim→ℝ) (j : Fin B.dim) :
    bbPair (∑i,q i•B.vec i) (B.vec j)=q j := by
  rw [bbPair_sum_left]
  simp only [bbPair_smul_left,B.orthonormal,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem proj_coeff {m l : ℕ} (B : HarmonicBasis m l) (f : BB m) (j : Fin B.dim) :
    bbPair (harmonicProj B f) (B.vec j)=bbPair f (B.vec j) :=
  basis_coeff B _ j

theorem proj_fix {m l : ℕ} (B : HarmonicBasis m l) (f : BB m) (hf : HarmonicDegree m l f) :
    harmonicProj B f=f := by
  obtain ⟨q,hq⟩ := (B.span_iff _).1 hf
  conv_lhs => rw [hq]
  change (∑i,bbPair (∑j,q j•B.vec j) (B.vec i)•B.vec i)=f
  simp_rw [basis_coeff]
  exact hq.symm

theorem proj_pair {m l : ℕ} (B : HarmonicBasis m l) (f g : BB m) (hg : HarmonicDegree m l g) :
    bbPair (harmonicProj B f) g=bbPair f g := by
  obtain ⟨q,hq⟩ := (B.span_iff _).1 hg
  rw [hq,bbPair_sum_right,bbPair_sum_right]
  simp_rw [bbPair_smul_right,proj_coeff]

theorem proj_unique {m l : ℕ} (B : HarmonicBasis m l) (f p : BB m) (hp : HarmonicDegree m l p)
    (hc : ∀i,bbPair p (B.vec i)=bbPair f (B.vec i)) : p=harmonicProj B f := by
  rw [←proj_fix B p hp]
  change (∑i,bbPair p (B.vec i)•B.vec i)=_
  rw [show harmonicProj B f=(∑i,bbPair f (B.vec i)•B.vec i) from rfl]
  simp_rw [hc]

theorem bbPair_rotate {m n : ℕ} (i : ℤ) (f g : BB m) :
    bbPair (bbRotate m n i f) (bbRotate m n i g)=bbPair f g :=
  bbPair_orthogonal (rotate m n i) f g

theorem bbPair_rotate_left {m n : ℕ} (i : ℤ) (f g : BB m) :
    bbPair (bbRotate m n i f) g=bbPair f (bbRotate m n (-i) g) := by
  rw [←bbPair_rotate (-i) (bbRotate m n i f) g,bbRotate_add,neg_add_cancel,bbRotate_zero]

theorem proj_commute {m l n : ℕ} (B : HarmonicBasis m l) (H : HarmonicInvariant m l)
    (i : ℤ) (f : BB m) :
    harmonicProj B (bbRotate m n i f)=bbRotate m n i (harmonicProj B f) := by
  symm
  apply proj_unique B _ _ (H (rotate m n i) _ (proj_mem B f))
  intro j
  change bbPair (bbRotate m n i (harmonicProj B f)) (B.vec j)=bbPair (bbRotate m n i f) (B.vec j)
  rw [bbPair_rotate_left,bbPair_rotate_left]
  exact proj_pair B f _ (H (rotate m n (-i)) _ (basis_mem B j))

/-- The actual L² inner product after the explicitly constructed orthogonal
projection onto the degree-l spherical harmonic subspace. -/
def harmonicForm {m l : ℕ} (B : HarmonicBasis m l) : BB m→ₗ[ℝ]BB m→ₗ[ℝ]ℝ :=
  LinearMap.mk₂ ℝ (fun f g=>bbPair (harmonicProj B f) (harmonicProj B g))
    (by intros; rw [map_add,bbPair_add_left])
    (by intros; rw [map_smul,bbPair_smul_left])
    (by intros; rw [map_add,bbPair_add_right])
    (by intros; rw [map_smul,bbPair_smul_right])

theorem harmonicForm_rotate {m l n : ℕ} (B : HarmonicBasis m l)
    (H : HarmonicInvariant m l) (i : ℤ) (f g : BB m) :
    harmonicForm B (bbRotate m n i f) (bbRotate m n i g)=harmonicForm B f g := by
  change bbPair (harmonicProj B (bbRotate m n i f)) (harmonicProj B (bbRotate m n i g))=
    bbPair (harmonicProj B f) (harmonicProj B g)
  rw [proj_commute B H,proj_commute B H,bbPair_rotate]

def harmonicNorm {m l : ℕ} (B : HarmonicBasis m l) (f : BB m) : ℝ :=
  Real.sqrt (harmonicForm B f f)
end
end Bacher
