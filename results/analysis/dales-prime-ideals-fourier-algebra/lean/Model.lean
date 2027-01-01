import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic
open Set Filter Topology
namespace Dales
noncomputable section
open scoped Classical
universe u v
structure Data (Γ : Type u) [AddCommGroup Γ] (B : Type v)
    [NormedCommRing B] [NormedAlgebra ℂ B] where
  ev : B →ₐ[ℂ] (Γ → ℂ)
  inj : Function.Injective ev
  norm_ev : ∀ b γ, ‖ev b γ‖ ≤ ‖b‖
  A : Ideal B
  closed_A : IsClosed (A : Set B)
  single : Γ → B
  single_mem : ∀ γ, single γ ∈ A
  single_norm : ∀ γ, ‖single γ‖ ≤ 1
  single_ev : ∀ γ δ, ev (single γ) δ = if γ=δ then 1 else 0
  shift : Γ → B → B
  shift_ev : ∀ c b γ, ev (shift c b) γ = ev b (γ-c)
  shift_norm : ∀ c b, ‖shift c b‖ = ‖b‖
  shift_mem : ∀ c b, b ∈ A → shift c b ∈ A
  star_exists : ∀ b, ∃ d : B, ∀ γ, ev d γ = star (ev b γ)
  dense_finite : ∀ b ∈ A, b ∈ closure {x : B | x∈A ∧ {γ | ev x γ ≠ 0}.Finite}

variable {Γ : Type u} [AddCommGroup Γ] {B : Type v}
  [NormedCommRing B] [NormedAlgebra ℂ B]
variable (D : Data Γ B)
def coeff (γ : Γ) : B →L[ℂ] ℂ :=
  ((Pi.evalAlgHom ℂ (fun _ : Γ => ℂ) γ).comp D.ev).toLinearMap.mkContinuous 1
    (by intro b; simpa using D.norm_ev b γ)
@[simp] theorem coeff_apply (γ : Γ) (b : B) : coeff D γ b = D.ev b γ := rfl
@[simp] theorem ev_mul (a b : B) (γ : Γ) : D.ev (a*b) γ = D.ev a γ * D.ev b γ := by simp
@[simp] theorem ev_add (a b : B) (γ : Γ) : D.ev (a+b) γ = D.ev a γ + D.ev b γ := by simp
@[simp] theorem ev_sub (a b : B) (γ : Γ) : D.ev (a-b) γ = D.ev a γ - D.ev b γ := by simp
@[simp] theorem ev_one (γ : Γ) : D.ev 1 γ = 1 := by simp
@[simp] theorem ev_zero (γ : Γ) : D.ev 0 γ = 0 := by simp
@[simp] theorem ev_pow (a : B) (k : ℕ) (γ : Γ) : D.ev (a^k) γ = (D.ev a γ)^k := by simp
@[simp] theorem ev_smul (r : ℂ) (a : B) (γ : Γ) : D.ev (r • a) γ = r * D.ev a γ := by simp
theorem ev_tsum {f : ℕ → B} (hf : Summable f) (γ : Γ) :
    D.ev (∑' j, f j) γ = ∑' j, D.ev (f j) γ := by
  simpa only [coeff_apply] using (coeff D γ).map_tsum hf
theorem tsum_mem {f : ℕ → B} (hf : Summable f) (h : ∀ j, f j ∈ D.A) :
    ∑' j, f j ∈ D.A := D.closed_A.mem_of_tendsto hf.hasSum (Eventually.of_forall fun s => D.A.sum_mem fun j _ => h j)
def synth (s : Finset Γ) (f : Γ → ℂ) : B :=
  ∑ γ ∈ s, f γ • D.single γ
theorem synth_mem (s : Finset Γ) (f : Γ → ℂ) : synth D s f ∈ D.A := by
  apply D.A.sum_mem
  intro i hi
  rw [Algebra.smul_def]; exact D.A.mul_mem_left _ (D.single_mem i)
theorem synth_ev (s : Finset Γ) (f : Γ → ℂ) (γ : Γ) :
    D.ev (synth D s f) γ = if γ∈s then f γ else 0 := by
  classical
  unfold synth
  simp only [map_sum,Finset.sum_apply,ev_smul,D.single_ev,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq']
def coeffBall (C : ℝ) : Set (Γ→ℂ) := {a | ∃ b : B, ‖b‖≤C ∧ a=D.ev b}
def RealPositive (b : B) : Prop := ∀ γ, ∃ x : ℝ, 0<x ∧ D.ev b γ=(x:ℂ)
structure Windows where
  w : ℕ → B
  support : ℕ → Finset Γ
  exact_support : ∀ n γ, γ∈support n ↔ D.ev (w n) γ ≠ 0
  nonneg : ∀ n γ, ∃ x : ℝ, 0≤x ∧ D.ev (w n) γ=(x:ℂ)
  mem_A : ∀ n, w n∈D.A
  unit_norm : ∀ n, ‖w n‖≤1
  converges : ∀ γ, Tendsto (fun n => D.ev (w n) γ) atTop (𝓝 1)
end
end Dales
