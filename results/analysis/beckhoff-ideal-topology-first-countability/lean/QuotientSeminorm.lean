import UniformModel
import Mathlib.Analysis.Normed.Group.Quotient
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
def idealSubmodule (I : Id B) : Submodule ℂ B where
  carrier := I.val
  zero_mem' := I.2.zero
  add_mem' := I.2.add
  smul_mem' := I.2.smul
instance (I : Id B) : IsClosed (idealSubmodule I : Set B) := I.2.closed
def qNorm (I : Id B) (a : B) : ℝ := ‖(Submodule.Quotient.mk a : B ⧸ idealSubmodule I)‖
theorem qNorm_nonneg (I : Id B) (a : B) : 0≤qNorm I a := norm_nonneg _
theorem qNorm_le (I : Id B) (a : B) : qNorm I a≤‖a‖ :=
  Submodule.Quotient.norm_mk_le _ _
theorem qNorm_mul (I : Id B) (a b : B) : qNorm I (a*b)≤qNorm I a*qNorm I b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let C := qNorm I a+qNorm I b+1
  have hC : 0<C := by unfold C; linarith only [qNorm_nonneg I a,qNorm_nonneg I b]
  let δ := min 1 (ε/C)
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hε hC)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδC : δ*C≤ε := (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨a',ha',ha⟩ := Submodule.Quotient.norm_mk_lt
    (Submodule.Quotient.mk a : B ⧸ idealSubmodule I) hδ
  obtain ⟨b',hb',hb⟩ := Submodule.Quotient.norm_mk_lt
    (Submodule.Quotient.mk b : B ⧸ idealSubmodule I) hδ
  have hae : a'-a∈I.val := (Submodule.Quotient.eq _).mp ha'
  have hbe : b'-b∈I.val := (Submodule.Quotient.eq _).mp hb'
  have hmul : a'*b'-a*b∈I.val := by
    have hh : a'*b'-a*b = (a'-a)*b'+a*(b'-b) := by noncomm_ring
    rw [hh]
    exact I.2.add (I.2.mulRight b' hae) (I.2.mulLeft a hbe)
  have he : (Submodule.Quotient.mk (a'*b') : B ⧸ idealSubmodule I) =
      Submodule.Quotient.mk (a*b) := (Submodule.Quotient.eq _).mpr hmul
  have hEq : qNorm I (a*b)=qNorm I (a'*b') := congrArg norm he.symm
  have ha0 : ‖a'‖≤qNorm I a+δ := ha.le
  have hb0 : ‖b'‖≤qNorm I b+δ := hb.le
  have hm := mul_le_mul ha0 hb0 (norm_nonneg _) (add_nonneg (qNorm_nonneg I a) hδ.le)
  calc
    _ = qNorm I (a'*b') := hEq
    _ ≤ ‖a'*b'‖ := qNorm_le _ _
    _ ≤ ‖a'‖*‖b'‖ := norm_mul_le _ _
    _ ≤ (qNorm I a+δ)*(qNorm I b+δ) := hm
    _ ≤ qNorm I a*qNorm I b+ε := by
      have hh := mul_le_mul_of_nonneg_left hδ1 hδ.le
      dsimp [C] at hδC
      nlinarith only [hh,hδC]
theorem qNorm_isSP (I : Id B) : IsSP (qNorm I) where
  nonneg := qNorm_nonneg I
  zero := by unfold qNorm; simp
  add a b := by
    unfold qNorm
    rw [Submodule.Quotient.mk_add]
    exact norm_add_le _ _
  smul c a := by
    unfold qNorm
    rw [Submodule.Quotient.mk_smul]
    exact norm_smul _ _
  mul := qNorm_mul I
theorem qNorm_zero_iff (I : Id B) (a : B) : qNorm I a=0 ↔ a∈I.val := by
  unfold qNorm
  rw [norm_eq_zero,Submodule.Quotient.mk_eq_zero]
  rfl
def qS (I : Id B) (k : ℕ) : S B k :=
  ⟨qNorm I,qNorm_isSP I,fun a => (qNorm_le _ _).trans (by
    have hk : (1:ℝ)≤(k:ℝ)+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg k)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (norm_nonneg a))⟩
theorem kerS_qS (I : Id B) (k : ℕ) : kerS (qS I k)=I := by
  apply Subtype.ext
  ext a
  exact qNorm_zero_iff I a
theorem kerS_surjective (k : ℕ) : Function.Surjective (@kerS B _ _ k) :=
  fun I => ⟨qS I k,kerS_qS I k⟩
end
end Beckhoff
