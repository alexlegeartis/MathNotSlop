import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Sequences
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
/-- A normed complex space given zero multiplication. -/
def Z (H : Type) := H
instance {H : Type} [NormedAddCommGroup H] : NormedAddCommGroup (Z H) :=
  inferInstanceAs (NormedAddCommGroup H)
instance {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] : NormedSpace ℂ (Z H) :=
  inferInstanceAs (NormedSpace ℂ H)
instance {H : Type} [NormedAddCommGroup H] : Mul (Z H) := ⟨fun _ _ => 0⟩
@[simp] theorem Z_mul {H : Type} [NormedAddCommGroup H] (x y : Z H) : x*y=0 := rfl
instance {H : Type} [NormedAddCommGroup H] : NonUnitalCommRing (Z H) where
  mul_assoc := by intros; simp
  mul_comm := by intros; simp
  zero_mul := by intros; simp
  mul_zero := by intros; simp
  left_distrib := by intros; simp
  right_distrib := by intros; simp
instance {H : Type} [NormedAddCommGroup H] : NonUnitalNormedRing (Z H) where
  norm_mul_le := by intro a b; simp; positivity
  dist_eq := dist_eq_norm_neg_add
instance {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] : IsScalarTower ℂ (Z H) (Z H) where
  smul_assoc := by intros; simp [SMul.smul]
instance {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] : SMulCommClass ℂ (Z H) (Z H) where
  smul_comm := by intros; simp [SMul.smul]
instance {H : Type} [NormedAddCommGroup H] [CompleteSpace H] : CompleteSpace (Z H) :=
  inferInstanceAs (CompleteSpace H)
instance {H : Type} [NormedAddCommGroup H] [SeparableSpace H] : SeparableSpace (Z H) :=
  inferInstanceAs (SeparableSpace H)
/-- Genuine L1-normed square-zero unitization, using Mathlib's L1 unitization. -/
abbrev A (H : Type) := WithLp 1 (Unitization ℂ (Z H))
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
def make (a : ℂ) (x : H) : A H := WithLp.toLp 1 ⟨a,x⟩
def scalar (a : A H) : ℂ := (WithLp.ofLp a).fst
def vec (a : A H) : H := (WithLp.ofLp a).snd
@[simp] theorem scalar_make (a : ℂ) (x : H) : scalar (make a x)=a := rfl
@[simp] theorem vec_make (a : ℂ) (x : H) : vec (make a x)=x := rfl
theorem make_scalar_vec (a : A H) : make (scalar a) (vec a)=a := by cases a; rfl
theorem A_ext {a b : A H} (h1 : scalar a=scalar b) (h2 : vec a=vec b) : a=b := by
  rw [← make_scalar_vec a, ← make_scalar_vec b,h1,h2]
@[simp] theorem scalar_zero : scalar (0:A H)=0 := rfl
@[simp] theorem vec_zero : vec (0:A H)=0 := rfl
@[simp] theorem scalar_one : scalar (1:A H)=1 := rfl
@[simp] theorem vec_one : vec (1:A H)=0 := rfl
@[simp] theorem scalar_add (a b : A H) : scalar (a+b)=scalar a+scalar b := rfl
@[simp] theorem vec_add (a b : A H) : vec (a+b)=vec a+vec b := rfl
@[simp] theorem scalar_neg (a : A H) : scalar (-a)=-scalar a := rfl
@[simp] theorem vec_neg (a : A H) : vec (-a)=-vec a := rfl
@[simp] theorem scalar_smul (c : ℂ) (a : A H) : scalar (c • a)=c*scalar a := rfl
@[simp] theorem vec_smul (c : ℂ) (a : A H) : vec (c • a)=c • vec a := rfl
@[simp] theorem scalar_mul (a b : A H) : scalar (a*b)=scalar a*scalar b := rfl
@[simp] theorem vec_mul (a b : A H) : vec (a*b)=scalar a • vec b+scalar b • vec a := by
  unfold vec scalar
  simp only [WithLp.unitization_mul,Unitization.snd_mul,Z_mul,add_zero]
  rfl
theorem A_norm (a : A H) : ‖a‖=‖scalar a‖+‖vec a‖ := WithLp.unitization_norm_def a
theorem A_comm (a b : A H) : a*b=b*a := by
  apply A_ext <;> simp [mul_comm,add_comm]
theorem scalar_cont : Continuous (scalar (H:=H)) := by
  unfold scalar
  have hh : Continuous (fun x : A H => (WithLp.unitization_addEquiv_prod ℂ (Z H)) x) :=
    (WithLp.uniformEquiv_unitization_addEquiv_prod ℂ (Z H)).continuous
  exact (WithLp.continuous_fst 1 ℂ (Z H)).comp hh
theorem vec_cont : Continuous (vec (H:=H)) := by
  unfold vec
  have hh : Continuous (fun x : A H => (WithLp.unitization_addEquiv_prod ℂ (Z H)) x) :=
    (WithLp.uniformEquiv_unitization_addEquiv_prod ℂ (Z H)).continuous
  exact (WithLp.continuous_snd 1 ℂ (Z H)).comp hh
theorem make_cont : Continuous (fun z : ℂ×H => make z.1 z.2) := by
  have hh := (WithLp.uniformEquiv_unitization_addEquiv_prod ℂ (Z H)).symm.continuous
  exact hh.comp (WithLp.prod_continuous_toLp 1 ℂ (Z H))
end
end Beckhoff
