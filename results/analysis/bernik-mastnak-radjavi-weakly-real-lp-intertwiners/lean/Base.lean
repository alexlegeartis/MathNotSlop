import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic
namespace BMR
open Complex
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X]

def Separating (R : Submodule ℝ X) : Prop :=
  ∀ x ∈ R, I • x ∈ R → x = 0

def mix (R : Submodule ℝ X) : Set X :=
  {z | ∃ x ∈ R, ∃ y ∈ R, x + I • y = z}

structure WeakRealForm (R : Submodule ℝ X) : Prop where
  closed : IsClosed (R : Set X)
  sep : Separating R
  dense : Dense (mix R)

structure RealForm (R : Submodule ℝ X) : Prop where
  closed : IsClosed (R : Set X)
  sep : Separating R
  all : ∀ z, z ∈ mix R

abbrev Operator (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] X
abbrev Collection (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] := Set (Operator X)

def InvReal (C : Collection X) (R : Submodule ℝ X) : Prop :=
  ∀ A ∈ C, ∀ x ∈ R, A x ∈ R

def InvComplex (C : Collection X) (R : Submodule ℂ X) : Prop :=
  ∀ A ∈ C, ∀ x ∈ R, A x ∈ R

def WeaklyReal (C : Collection X) : Prop :=
  ∃ R : Submodule ℝ X, WeakRealForm R ∧ InvReal C R

def IsRealCollection (C : Collection X) : Prop :=
  ∃ R : Submodule ℝ X, RealForm R ∧ InvReal C R

def IsSemigroup (C : Collection X) : Prop :=
  C.Nonempty ∧ ∀ A ∈ C, ∀ B ∈ C, A * B ∈ C

def Irreducible (C : Collection X) : Prop :=
  ∀ M : Submodule ℂ X, IsClosed (M : Set X) → InvComplex C M → M = ⊥ ∨ M = ⊤

def RankLEOne (A : Operator X) : Prop :=
  ∃ r : X, LinearMap.range A.toLinearMap ≤ Submodule.span ℂ {r}

def RealSpectrum (A : Operator X) : Prop :=
  ∀ z ∈ spectrum ℂ A, z.im = 0

def Intertwines (C : Collection X) (T : Operator X) (C' : Collection X) : Prop :=
  ∀ A ∈ C, ∃ B ∈ C', A * T = T * B

def realDual (R : Submodule ℝ X) : Set (X →L[ℂ] ℂ) :=
  {f | ∀ r ∈ R, (f r).im = 0}

def rankOp (r : X) (f : X →L[ℂ] ℂ) : Operator X := f.smulRight r

@[simp] lemma rankOp_apply (r : X) (f : X →L[ℂ] ℂ) (x : X) : rankOp r f x = f x • r := rfl

def rankFamily (R : Submodule ℝ X) : Collection X :=
  {A | ∃ r ∈ R, ∃ f ∈ realDual R, A = rankOp r f}

lemma real_of_im_zero {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [h]

lemma real_smul_complex (a : ℝ) (x : X) : a • x = (a:ℂ) • x :=
  RCLike.real_smul_eq_coe_smul (K:=ℂ) a x

lemma real_smul_mem {R : Submodule ℝ X} {r : X} (hr : r∈R) {z : ℂ} (hz : z.im=0) :
    z • r ∈ R := by
  rw [← real_of_im_zero hz,← real_smul_complex]
  exact R.smul_mem _ hr

lemma weak_nonzero [Nontrivial X] {R : Submodule ℝ X} (h : WeakRealForm R) :
    ∃ r ∈ R, r≠0 := by
  by_contra! H
  have hs : mix R ⊆ ({0} : Set X) := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    rw [H x hx,H y hy]
    simp
  obtain ⟨w,hw⟩ := exists_ne (0:X)
  have hc : closure (mix R) ⊆ ({0} : Set X) := closure_minimal hs isClosed_singleton
  have H' := hc (show w ∈ closure (mix R) by rw [h.dense.closure_eq]; trivial)
  exact hw (by simpa using H')
end
end BMR
