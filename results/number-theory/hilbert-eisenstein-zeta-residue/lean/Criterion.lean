import DR

namespace EisensteinCongruence

variable {F : Type*} [Field F]

theorem residue_cutoff (V : Valuation F) {z u ρ logu : F} {b k m : ℤ}
    (hm : 0 < m)
    (vlog : V.val logu = (b : WithTop ℤ))
    (vu : V.val u = (b+k : ℤ))
    (cl : ((b+k : ℤ) : WithTop ℤ) ≤ V.val (u*z-ρ*logu)) :
    V.val z ≤ ((-m : ℤ) : WithTop ℤ) ↔
      V.val ρ + (m : WithTop ℤ) ≤ (k : WithTop ℤ) := by
  have E := effective_pole V vu cl
  have ER := V.mul ρ logu
  rw [vlog] at ER
  cases hρ : V.val ρ with
  | top =>
    rw [hρ] at ER
    simp only [top_add] at ER
    rw [ER, if_neg (not_lt_of_ge le_top)] at E
    constructor
    · intro h
      have hh := E.trans h
      have hn : ¬ (0 : WithTop ℤ) ≤ ((-m : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_zero, WithTop.coe_le_coe]
        linarith
      exact False.elim (hn hh)
    · simp
  | coe r =>
    rw [hρ,← WithTop.coe_add] at ER
    rw [ER] at E
    rw [← WithTop.coe_add,WithTop.coe_le_coe]
    by_cases h : r < k
    · have h' : ((r+b:ℤ):WithTop ℤ) < ((b+k:ℤ):WithTop ℤ) :=
        WithTop.coe_lt_coe.mpr (by linarith)
      rw [if_pos h'] at E
      obtain ⟨R,hR,hZ⟩ := E
      have ee : r+b=R := WithTop.coe_inj.mp hR
      rw [hZ,WithTop.coe_le_coe]
      constructor <;> intro H <;> linarith
    · have h' : ¬ ((r+b:ℤ):WithTop ℤ) < ((b+k:ℤ):WithTop ℤ) := by
        rw [WithTop.coe_lt_coe]; linarith [le_of_not_gt h]
      rw [if_neg h'] at E
      constructor
      · intro H
        have hh := E.trans H
        rw [← WithTop.coe_zero,WithTop.coe_le_coe] at hh
        linarith
      · intro H
        linarith [le_of_not_gt h]

theorem finite_value (V : Valuation F) {a : F} (ha : a ≠ 0) : V.val a ≠ ⊤ := by
  intro H
  have z := V.mul a a⁻¹
  rw [mul_inv_cancel₀ ha,V.one,H,top_add] at z
  exact WithTop.coe_ne_top (show ((0:ℤ):WithTop ℤ)=⊤ from z)

theorem normalized_coeff_cutoff {ι : Type*} (V : Valuation F)
    {c : F} (hc : c ≠ 0) {raw normalized : ι → F} (first : ι)
    (first_one : raw first = 1)
    (rawIntegral : ∀ i, 0 ≤ V.val (raw i))
    (normMul : ∀ i, c*normalized i=raw i) {m : ℤ} :
    (∀ i, (m:WithTop ℤ) ≤ V.val (normalized i)) ↔ V.val c ≤ ((-m:ℤ):WithTop ℤ) := by
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (finite_value V hc)
  have he : V.val c=(r : WithTop ℤ) := hr.symm
  constructor
  · intro H
    have hh := congrArg V.val (normMul first)
    rw [V.mul,he,first_one,V.one] at hh
    cases hn : V.val (normalized first) with
    | top => simp [hn] at hh
    | coe t =>
      rw [hn,← WithTop.coe_add,← WithTop.coe_zero,WithTop.coe_inj] at hh
      have hi := H first
      rw [hn,WithTop.coe_le_coe] at hi
      rw [he,WithTop.coe_le_coe]
      linarith
  · intro H i
    rw [he,WithTop.coe_le_coe] at H
    have hh := congrArg V.val (normMul i)
    rw [V.mul,he] at hh
    have hi := rawIntegral i
    rw [← hh] at hi
    cases hn : V.val (normalized i) with
    | top => simp
    | coe t =>
      rw [hn,← WithTop.coe_add,← WithTop.coe_zero,WithTop.coe_le_coe] at hi
      rw [WithTop.coe_le_coe]
      linarith

#print axioms residue_cutoff
#print axioms normalized_coeff_cutoff
end EisensteinCongruence
