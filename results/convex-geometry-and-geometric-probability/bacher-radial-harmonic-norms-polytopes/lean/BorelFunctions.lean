import Surface
import RadialRotation
import Mathlib.LinearAlgebra.BilinearMap
open scoped BigOperators Real InnerProductSpace ENNReal NNReal Topology
open Set Function MeasureTheory Filter Bornology
namespace Bacher
noncomputable section

/-- Actual pointwise bounded Borel real functions, closed under vector
space operations. No arbitrary placeholder for L² data. -/
def BBSub (X : Type*) [MeasurableSpace X] : Submodule ℝ (X→ℝ) where
  carrier := {f|Measurable f ∧ ∃C : ℝ,∀x,|f x|≤C}
  zero_mem' := ⟨measurable_const,⟨0,fun _=>by simp⟩⟩
  add_mem' := by
    rintro f g ⟨hf,C,hC⟩ ⟨hg,D,hD⟩
    refine ⟨hf.add hg,C+D,fun x=>?_⟩
    exact (abs_add_le (f x) (g x)).trans (add_le_add (hC x) (hD x))
  smul_mem' := by
    rintro c f ⟨hf,C,hC⟩
    refine ⟨measurable_const.mul hf,|c| * C,fun x=>?_⟩
    change |c*f x|≤_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

abbrev BB (m : ℕ) := ↥(BBSub (Sph m))

theorem bb_measurable {m : ℕ} (f : BB m) : Measurable f.1 := f.2.1
theorem bb_bound {m : ℕ} (f : BB m) : ∃C : ℝ,0≤C ∧ ∀x,|f.1 x|≤C := by
  obtain ⟨C,hC⟩ := f.2.2
  exact ⟨|C|,abs_nonneg _,fun x=>(hC x).trans (le_abs_self _)⟩

def bbCompose {m : ℕ} (f : BB m) (g : Sph m→Sph m) (hg : Measurable g) : BB m :=
  ⟨f.1 ∘ g,f.2.1.comp hg,by obtain ⟨C,hC⟩ := f.2.2; exact ⟨C,fun x=>hC _⟩⟩

def bbOrthogonal {m : ℕ} (L : Space m≃ₗᵢ[ℝ]Space m) : BB m→ₗ[ℝ]BB m where
  toFun := fun f=>bbCompose f (sphRotate L.symm) (sphRotate_measurable L.symm)
  map_add' f g := by apply Subtype.ext; funext x; rfl
  map_smul' c f := by apply Subtype.ext; funext x; rfl

def bbRotate (m n : ℕ) (j : ℤ) : BB m→ₗ[ℝ]BB m := bbOrthogonal (rotate m n j)

theorem bbRotate_apply (m n : ℕ) (j : ℤ) (f : BB m) (x : Sph m) :
    (bbRotate m n j f).1 x=f.1 (sphRotate (rotate m n (-j)) x) := by
  unfold bbRotate bbOrthogonal bbCompose
  change f.1 (sphRotate (rotate m n j).symm x)=_
  apply congrArg f.1; apply Subtype.ext; exact rotate_symm_apply m n j x

theorem bbRotate_zero (m n : ℕ) (f : BB m) : bbRotate m n 0 f=f := by
  apply Subtype.ext; funext x
  rw [bbRotate_apply,neg_zero]
  apply congrArg f.1; apply Subtype.ext; exact rotate_zero m n x

theorem bbRotate_add (m n : ℕ) (i j : ℤ) (f : BB m) :
    bbRotate m n i (bbRotate m n j f)=bbRotate m n (i+j) f := by
  apply Subtype.ext; funext x
  rw [bbRotate_apply,bbRotate_apply,bbRotate_apply]
  apply congrArg f.1; apply Subtype.ext
  change rotate m n (-j) (rotate m n (-i) x)=rotate m n (-(i+j)) x
  rw [rotate_add,show -j + -i= -(i+j) by ring]

theorem radial_sph_continuous {m : ℕ} {A : Set (Space m)} (hA : A.Finite) (hN : ∀a∈A,‖a‖≤2)
    (hb : IsBounded (halfBody A)) : Continuous (fun x : Sph m=>radial A x.1) := by
  unfold radial
  exact ((gauge_continuous hA hN).comp continuous_subtype_val).inv₀ (fun x=>(gauge_pos_of_bounded hA hb (sph_ne_zero x)).ne')

theorem radial_sph_bound {m : ℕ} {A : Set (Space m)} (hA : A.Finite) (hb : IsBounded (halfBody A)) :
    ∃C : ℝ,∀x : Sph m,|radial A x.1|≤C := by
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:Space m)
  refine ⟨R,fun x=>?_⟩
  have hp : 0<radial A x.1 := inv_pos.mpr (gauge_pos_of_bounded hA hb (sph_ne_zero x))
  have hy : radial A x.1•x.1∈halfBody A := (ray_membership hA hb (sph_ne_zero x) hp.le).mpr le_rfl
  have H := hR hy
  change dist (radial A x.1•x.1) 0≤R at H
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,sph_norm,mul_one] at H
  exact H

/-- The actual radial function itself is bounded Borel on the actual unit
sphere, without requiring the identity map on ℝ to be globally bounded. -/
def radialBB {m : ℕ} (A : Set (Space m)) (hA : A.Finite) (hN : ∀a∈A,‖a‖≤2) (hb : IsBounded (halfBody A)) : BB m :=
  ⟨fun x=>radial A x.1,(radial_sph_continuous hA hN hb).measurable,radial_sph_bound hA hb⟩

def transformBB {m : ℕ} (A : Set (Space m)) (hA : A.Finite) (hN : ∀a∈A,‖a‖≤2)
    (hb : IsBounded (halfBody A)) (ψ : ℝ→ℝ) (hm : Measurable ψ)
    (hψ : ∃C : ℝ,∀x : Sph m,|ψ (radial A x.1)|≤C) : BB m :=
  ⟨fun x=>ψ (radial A x.1),hm.comp (radial_sph_continuous hA hN hb).measurable,hψ⟩
end
end Bacher
