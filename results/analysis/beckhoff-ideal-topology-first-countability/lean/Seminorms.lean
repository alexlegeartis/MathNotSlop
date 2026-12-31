import CompactAvoid
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators
open Filter Set
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
def pLin (π : B→ₐ[ℂ] A H) (T : H→ₗ[ℂ] H) (a : B) : ℝ :=
  ‖scalar (π a)‖+‖T (vec (π a))‖
theorem pLin_isSP (π : B→ₐ[ℂ] A H) (T : H→ₗ[ℂ] H) : IsSP (pLin π T) := by
  constructor
  · intro a; unfold pLin; positivity
  · simp [pLin]
  · intro a b
    simp only [pLin,map_add,scalar_add,vec_add]
    linarith only [norm_add_le (scalar (π a)) (scalar (π b)),
      norm_add_le (T (vec (π a))) (T (vec (π b)))]
  · intro c a
    simp only [pLin,map_smul,scalar_smul,vec_smul,norm_smul,norm_mul,mul_add]
  · intro a b
    simp only [pLin,map_mul,scalar_mul,vec_mul,map_add,map_smul,norm_mul]
    have h := norm_add_le (scalar (π a) • T (vec (π b))) (scalar (π b) • T (vec (π a)))
    rw [norm_smul,norm_smul] at h
    have hn : 0 ≤ ‖T (vec (π a))‖ * ‖T (vec (π b))‖ := by positivity
    nlinarith only [h,hn]
theorem pLin_bound (π : B→ₐ[ℂ] A H) (T : H→ₗ[ℂ] H) {C L : ℝ}
    (hC : 1≤C) (hL : 0≤L) (hπ : ∀ a, ‖π a‖≤L*‖a‖)
    (hT : ∀ y, ‖T y‖≤C*‖y‖) (a : B) : pLin π T a≤C*L*‖a‖ := by
  calc
    _ ≤ C*‖π a‖ := by
      unfold pLin
      rw [A_norm,mul_add]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (norm_nonneg (scalar (π a)))) (hT _)
    _ ≤ C*(L*‖a‖) := mul_le_mul_of_nonneg_left (hπ a) (zero_le_one.trans hC)
    _ = _ := by ring
def pS (π : B→ₐ[ℂ] A H) (T : H→ₗ[ℂ] H) (k : ℕ)
    (hb : ∀ a, pLin π T a≤((k:ℝ)+1)*‖a‖) : S B k :=
  ⟨pLin π T,pLin_isSP π T,hb⟩
theorem pS_mem_ker (π : B→ₐ[ℂ] A H) (T : H→ₗ[ℂ] H) (k : ℕ)
    (hb : ∀ a,pLin π T a≤((k:ℝ)+1)*‖a‖) (a : B) :
    a∈(kerS (pS π T k hb)).val ↔ scalar (π a)=0 ∧ T (vec (π a))=0 := by
  rw [kerS_mem]
  change ‖scalar (π a)‖+‖T (vec (π a))‖=0 ↔ _
  constructor
  · intro he
    constructor
    · exact norm_eq_zero.mp (by linarith only [he,norm_nonneg (scalar (π a)),norm_nonneg (T (vec (π a)))])
    · exact norm_eq_zero.mp (by linarith only [he,norm_nonneg (scalar (π a)),norm_nonneg (T (vec (π a)))])
  · rintro ⟨h1,h2⟩; simp [h1,h2]
theorem pLin_id (π : B→ₐ[ℂ] A H) (a : B) :
    pLin π LinearMap.id a=‖π a‖ := by simp [pLin,A_norm]
theorem choose_k_bound {C : ℝ} (hC : 0 ≤ C) : ∃ k : ℕ, C≤(k:ℝ)+1 := by
  obtain ⟨k,hk⟩ := exists_nat_ge C
  exact ⟨k,by linarith only [hk]⟩
theorem pS_exists (π : B→ₐ[ℂ] A H) (T : H→ₗ[ℂ] H) {C L : ℝ}
    (hC : 1≤C) (hL : 0≤L) (hπ : ∀ a, ‖π a‖≤L*‖a‖)
    (hT : ∀ y, ‖T y‖≤C*‖y‖) :
    ∃ k : ℕ, ∀ a, pLin π T a≤((k:ℝ)+1)*‖a‖ := by
  obtain ⟨k,hk⟩ := choose_k_bound (mul_nonneg (zero_le_one.trans hC) hL)
  exact ⟨k,fun a => (pLin_bound π T hC hL hπ hT a).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg a))⟩
end
end Beckhoff
