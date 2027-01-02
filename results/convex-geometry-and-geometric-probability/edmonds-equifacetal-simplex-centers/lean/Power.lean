import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace Edmonds
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem power_inverse (A : Matrix I I ℝ) (ε : ℝ) (h : IsUnit (1 - ε • A)) :
    ∃ C ∈ Submodule.span ℝ (Set.range (fun n : ℕ => A^n)), (1 - ε • A)*C=1 := by
  let S := Submodule.span ℝ (Set.range (fun n : ℕ => A^n))
  have mem (n : ℕ) : A^n ∈ S := Submodule.subset_span ⟨n,rfl⟩
  have base : (1 : Matrix I I ℝ) ∈ S := by simpa using mem 0
  have stable : ∀ X ∈ S, A * X ∈ S := by
    intro X hx
    induction hx using Submodule.span_induction with
    | mem X hx => obtain ⟨n,rfl⟩ := hx; rw [←pow_succ']; exact mem _
    | zero => simpa using S.zero_mem
    | add x y _ _ a b => rw [mul_add]; exact S.add_mem a b
    | smul a x _ ih => rw [mul_smul_comm]; exact S.smul_mem a ih
  let f := LinearMap.mulLeft ℝ (1 - ε • A)
  have hf : ∀ X ∈ S, f X ∈ S := by
    intro X hx
    change (1 - ε • A)*X ∈ S
    rw [sub_mul,one_mul,smul_mul_assoc]
    exact S.sub_mem hx (S.smul_mem ε (stable X hx))
  have inj : Function.Injective (f.restrict hf) := by
    intro x y he
    exact Subtype.ext (h.mul_right_injective (congrArg Subtype.val he))
  obtain ⟨C,hC⟩ := LinearMap.surjective_of_injective inj ⟨1,base⟩
  exact ⟨C.val,C.property,congrArg Subtype.val hC⟩
theorem power_diag (A : Matrix I I ℝ) (h : ∀ n : ℕ, ∀ i j, (A^n) i i = (A^n) j j)
    {C : Matrix I I ℝ} (hc : C ∈ Submodule.span ℝ (Set.range (fun n : ℕ => A^n))) :
    ∀ i j, C i i = C j j := by
  intro i j
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨n,rfl⟩ := hx; exact h n i j
  | zero => rfl
  | add x y _ _ a b => simp only [Matrix.add_apply,a,b]
  | smul a x _ ih => simp only [Matrix.smul_apply,ih]
theorem inverse_rows {A C : Matrix I I ℝ} {ε k : ℝ}
    (h : A *ᵥ (fun _ => 1) = k • (fun _ => 1)) (hc : C * (1 - ε • A) = 1) :
    (1-ε*k) • (C *ᵥ (fun _ => 1)) = (fun _ => 1) := by
  have hh := congrArg (fun M : Matrix I I ℝ => M *ᵥ (fun _ => 1)) hc
  simp only [←Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec,h,Matrix.mulVec_sub,Matrix.mulVec_smul] at hh
  rwa [sub_smul,one_smul,mul_smul]
end Edmonds
