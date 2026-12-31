import Parts
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap InnerProductSpace
namespace BD
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem comm_add_left (B D C : Op H) : comm (B+D) C=comm B C+comm D C := by
  unfold comm; noncomm_ring
theorem comm_smul_left (c : ℂ) (B C : Op H) : comm (c•B) C=c•comm B C := by
  simp only [comm,smul_mul_assoc,mul_smul_comm,smul_sub]

/-- A direct equivalent reduction of the two Jordan part equations:
C=W*U, B0=W*T*V, and [B0,C]=i*C*(W*S).  It avoids the
inessential self-adjoint auxiliary D appearing in the pinned proof. -/
theorem one_comm_reduction (u v W T S : Op H)
    (hWV : W*v=1) (hVW : v*W=1)
    (hu : jordan u T=0) (hs : Complex.I • jordan v T=S) :
    ∃ B : Op H,comm B (W*u)=(W*u)*(W*S) := by
  let C := W*u
  have hU : T*u=u*star T := sub_eq_zero.mp hu
  have hV : v*star T-T*v=Complex.I•S := by
    have hh := congrArg (fun X : Op H=>Complex.I•X) hs
    rw [smul_smul,Complex.I_mul_I,neg_one_smul] at hh
    simpa [jordan,neg_sub] using hh
  have hc : comm (W*T*v) C=Complex.I • (C*(W*S)) := by
    calc
      _ = W*T*(v*W)*u-C*W*T*v := by dsimp [comm,C]; noncomm_ring
      _ = W*(T*u)-C*W*T*v := by rw [hVW,mul_one,mul_assoc]
      _ = C*star T-C*W*T*v := by rw [hU]; dsimp [C]; noncomm_ring
      _ = C*(W*v)*star T-C*W*T*v := by rw [hWV,mul_one]
      _ = C*W*(v*star T-T*v) := by noncomm_ring
      _ = _ := by rw [hV,mul_smul_comm,mul_assoc]
  refine ⟨(-Complex.I) • (W*T*v),?_⟩
  rw [comm_smul_left,hc,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

/-- Every E is reached by complexification of the self-adjoint test
operators in the Jordan range, without any closure or bounded lifting. -/
theorem all_comm_reduction (A W : Op H) (hWV : W*V A=1) (hVW : V A*W=1)
    (h : selfSet (H:=H)⊆jordanRange A) :
    ∀ E : Op H,∃ B : Op H,comm B (W*U A)=E*(W*U A) := by
  let C := W*U A
  have hS : ∀S : Op H,star S=S→∃B : Op H,comm B C=C*(W*S) := by
    intro S hs
    obtain ⟨T,hT⟩ := h (show S∈selfSet from hs)
    obtain ⟨hu,hv⟩ := jordan_parts_of_self A T S hs hT
    exact one_comm_reduction (U A) (V A) W T S hWV hVW hu hv
  intro E
  let Z := V A*E
  obtain ⟨B1,hB1⟩ := hS (U Z) (U_self Z)
  obtain ⟨B2,hB2⟩ := hS (V Z) (V_self Z)
  have he : comm (B1+Complex.I•B2) C=C*E := by
    rw [comm_add_left,comm_smul_left,hB1,hB2]
    calc
      _ = C*(W*(U Z+Complex.I•V Z)) := by rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm]
      _ = C*(W*Z) := by rw [← decompose]
      _ = C*E := by dsimp [Z]; rw [← mul_assoc W (V A) E,hWV,one_mul]
  refine ⟨B1+Complex.I•B2+E,?_⟩
  change comm (B1+Complex.I•B2+E) C=E*C
  rw [comm_add_left,he]
  unfold comm
  abel

theorem containment_forces_components (A : Op H) (h : selfSet (H:=H)⊆jordanRange A) :
    U A=0 ∧ IsUnit (V A) := by
  have hs : star (1:Op H)=1 := star_one (Op H)
  obtain ⟨T,hT⟩ := h (show (1:Op H)∈selfSet from hs)
  obtain ⟨hu,hv⟩ := jordan_parts_of_self A T 1 hs hT
  have hunit := V_invertible T (V A) (V_self A) hv
  obtain ⟨v,hv'⟩ := hunit
  let W : Op H := ↑v⁻¹
  have hWV : W*V A=1 := by rw [← hv']; exact v.inv_mul
  have hVW : V A*W=1 := by rw [← hv']; exact v.mul_inv
  have hc := range_inclusion_lemma (W*U A) (all_comm_reduction A W hWV hVW h)
  have hu0 := congrArg (fun X : Op H=>V A*X) hc
  change V A*(W*U A)=V A*0 at hu0
  rw [← mul_assoc,hVW,one_mul,mul_zero] at hu0
  exact ⟨hu0,⟨v,hv'⟩⟩

theorem containment_forces_skew_unit (A : Op H) (h : selfSet (H:=H)⊆jordanRange A) :
    star A= -A ∧ IsUnit A := by
  obtain ⟨hU,hV⟩ := containment_forces_components A h
  have hA : A=Complex.I•V A := by have hx:=decompose A; rwa [hU,zero_add] at hx
  constructor
  · rw [hA,star_smul,V_self,← neg_smul]
    simp
  · rw [hA,Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr Complex.I_ne_zero).map (algebraMap ℂ (Op H))).mul hV
end
end BD
