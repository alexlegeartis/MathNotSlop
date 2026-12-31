import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap InnerProductSpace
namespace BD
noncomputable section
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def comm (B C : Op H) : Op H := B*C-C*B
theorem comm_mul (B C D : Op H) : comm B (C*D)=comm B C*D+C*comm B D := by
  unfold comm
  noncomm_ring
theorem comm_pow_scaling (B C : Op H) (h : comm B C=C) (n : ℕ) :
    comm B (C^n)=n•C^n := by
  induction n with
  | zero=>simp [comm]
  | succ n ih =>
    rw [pow_succ',comm_mul,h,ih]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [← mul_assoc C (n:Op H) (C^n),← (Nat.cast_commute n C).eq,mul_assoc]
    exact add_comm _ _
theorem comm_norm (B C : Op H) : ‖comm B C‖≤2*‖B‖*‖C‖ := by
  unfold comm
  calc
    ‖B*C-C*B‖ ≤ ‖B*C‖+‖C*B‖ := norm_sub_le _ _
    _ ≤ ‖B‖*‖C‖+‖C‖*‖B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring
theorem nilpotent_of_comm_self (B C : Op H) (h : comm B C=C) : ∃n : ℕ,C^n=0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*‖B‖)
  refine ⟨n,?_⟩
  have hc := comm_norm B (C^n)
  rw [comm_pow_scaling B C h n,RCLike.norm_nsmul ℂ,nsmul_eq_mul] at hc
  by_contra hne
  have hpos : 0<‖C^n‖ := norm_pos_iff.mpr hne
  exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_right hn hpos)

/-- Direct ring identity, twice applying the derivation Leibniz rule.
This replaces the open-mapping/trace-duality proof of the same range lemma. -/
theorem comm_pow_two (B C E : Op H) (h : comm B C=E*C) (k : ℕ) :
    comm B (C^(k+2))=E*C^(k+2)+C*E*C^(k+1)+C^2*comm B (C^k) := by
  calc
    _ = E*C*C^(k+1)+C*comm B (C^(k+1)) := by
      rw [pow_succ' C (k+1),comm_mul,h]
    _ = E*C^(k+2)+C*(E*C*C^k+C*comm B (C^k)) := by
      rw [pow_succ' C k,comm_mul,h]
      rw [pow_succ' C (k+1)]
      simp only [pow_succ' C k]
      noncomm_ring
    _ = _ := by rw [pow_succ' C k,pow_two]; noncomm_ring

theorem nilpotent_sandwich (C E B : Op H) (k : ℕ)
    (hz : C^(k+2)=0) (h : comm B C=E*C) :
    C^(k+1)*E*C^(k+1)=0 := by
  have H := congrArg (fun X : Op H => C^k*X) (comm_pow_two B C E h k)
  have heq : C^k*(E*C^(k+2)+C*E*C^(k+1)+C^2*comm B (C^k))=
      C^k*E*C^(k+2)+C^(k+1)*E*C^(k+1)+C^(k+2)*comm B (C^k) := by
    rw [pow_succ C k,pow_add C k 2]
    -- C^(k+1)=C^k*C; C^(k+2)=C^k*C².
    noncomm_ring
  rw [heq,hz] at H
  simpa [comm] using H.symm

/-- An explicit rank-one bounded operator sends a prescribed nonzero
vector y to arbitrary x, with no finite dimensionality assumption. -/
theorem rank_one_send (x y : H) (hy : y≠0) : ∃ E : Op H,E y=x := by
  refine ⟨(inner ℂ y y)⁻¹ • rankOne ℂ x y,?_⟩
  have hi : inner ℂ y y≠0 := inner_self_ne_zero.mpr hy
  rw [ContinuousLinearMap.smul_apply, rankOne_apply,smul_smul,inv_mul_cancel₀ hi,one_smul]

theorem sandwich_separates (D : Op H) (h : ∀ E : Op H,D*E*D=0) : D=0 := by
  by_contra hD
  have hex : ∃x : H,D x≠0 := by
    by_contra! h
    apply hD; ext x; exact h x
  obtain ⟨x,hx⟩ := hex
  obtain ⟨E,hE⟩ := rank_one_send x (D x) hx
  have hh := DFunLike.congr_fun (h E) x
  change D (E (D x))=0 at hh
  rw [hE] at hh
  exact hx hh

/-- Exact range-inclusion lemma of the scientific note for actual bounded
operators on every complex Hilbert space, with an elementary proof. -/
theorem range_inclusion_lemma (C : Op H) (h : ∀E : Op H,∃B : Op H,comm B C=E*C) : C=0 := by
  classical
  obtain ⟨B,hB⟩ := h 1
  rw [one_mul] at hB
  have hn := nilpotent_of_comm_self B C hB
  by_contra hC
  let m := Nat.find hn
  have hmz : C^m=0 := Nat.find_spec hn
  have hm : 2≤m := by
    by_contra! hh
    have hsmall : m=0 ∨ m=1 := by omega
    rcases hsmall with he|he
    · rw [he,pow_zero] at hmz
      exact hC (by rw [← one_mul C,hmz,zero_mul])
    · rw [he,pow_one] at hmz
      exact hC hmz
  let k := m-2
  have hk : k+2=m := by dsimp [k]; omega
  have hz : C^(k+2)=0 := hk ▸ hmz
  have hd : C^(k+1)≠0 := Nat.find_min hn (show k+1<Nat.find hn by change k+1<m; omega)
  apply hd
  apply sandwich_separates
  intro E
  obtain ⟨BE,hBE⟩ := h E
  exact nilpotent_sandwich C E BE k hz hBE
end
end BD
