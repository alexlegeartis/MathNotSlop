import Reduction
open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap InnerProductSpace
namespace BD
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The converse already present in Battyányi Theorem 2, checked directly
with the actual witness T=(1/2) S A⁻¹. -/
theorem skew_unit_range_eq (A : Op H) (hA : star A= -A) (hAu : IsUnit A) :
    jordanRange A=selfSet := by
  apply Set.Subset.antisymm
  · rintro S ⟨T,rfl⟩
    exact jordan_star_skew A T hA
  · intro S hS
    change star S=S at hS
    obtain ⟨a,ha⟩ := hAu
    let W : Op H := ↑a⁻¹
    have hWA : W*A=1 := by rw [← ha]; exact a.inv_mul
    have hAW : A*W=1 := by rw [← ha]; exact a.mul_inv
    have h1 := congrArg star hWA
    rw [star_mul,hA,star_one (Op H),neg_mul] at h1
    have h2 : A*star W= -1 := neg_eq_iff_eq_neg.mp h1
    have hsw : star W= -W := by
      calc
        _ = W*(A*star W) := by rw [← mul_assoc,hWA,one_mul]
        _ = _ := by rw [h2,mul_neg,mul_one]
    let T : Op H := (1/2:ℂ) • (S*W)
    have hTA : T*A=(1/2:ℂ)•S := by dsimp [T]; rw [smul_mul_assoc,mul_assoc,hWA,mul_one]
    have hAT : A*star T= -((1/2:ℂ)•S) := by
      dsimp [T]
      rw [star_smul,star_mul,hsw,hS,mul_smul_comm]
      have hhalf : star (1/2:ℂ)=1/2 := by norm_num
      rw [hhalf,neg_mul,mul_neg,← mul_assoc,hAW,one_mul,smul_neg]
    refine ⟨T,?_⟩
    unfold jordan
    rw [hTA,hAT,sub_neg_eq_add,← add_smul]
    norm_num

theorem self_containment_iff (A : Op H) :
    selfSet (H:=H)⊆jordanRange A ↔ star A= -A ∧ IsUnit A := by
  constructor
  · exact containment_forces_skew_unit A
  · rintro ⟨hA,hAu⟩
    rw [skew_unit_range_eq A hA hAu]
theorem self_equality_iff (A : Op H) :
    jordanRange A=selfSet ↔ star A= -A ∧ IsUnit A := by
  constructor
  · intro h
    apply (self_containment_iff A).mp
    rw [h]
  · rintro ⟨hA,hAu⟩
    exact skew_unit_range_eq A hA hAu
/-- Exact answer to the historical proper-containment question. -/
theorem no_proper_self_containment (A : Op H) :
    ¬selfSet (H:=H) ⊂ jordanRange A := by
  intro h
  obtain ⟨hA,hAu⟩ := (self_containment_iff A).mp h.1
  exact h.2 ((skew_unit_range_eq A hA hAu).le)

theorem negI_star_self (S : Op H) (hS : star S=S) :
    star ((-Complex.I)•S)= -((-Complex.I)•S) := by
  rw [star_smul,hS,← neg_smul]
  simp
theorem I_star_self (S : Op H) (hS : star S=S) :
    star (Complex.I•S)= -(Complex.I•S) := by
  rw [star_smul,hS,← neg_smul]
  simp
theorem I_smul_cancel (A B : Op H) (h : Complex.I•A=Complex.I•B) : A=B := by
  have he := congrArg (fun X : Op H=>(-Complex.I)•X) h
  simp only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at he
  exact he
theorem I_smul_unit_iff (A : Op H) : IsUnit (Complex.I•A) ↔ IsUnit A := by
  rw [Algebra.smul_def,(Algebra.commute_algebraMap_left Complex.I A).isUnit_mul_iff]
  have hi : IsUnit (algebraMap ℂ (Op H) Complex.I) :=
    (isUnit_iff_ne_zero.mpr Complex.I_ne_zero).map (algebraMap ℂ (Op H))
  simp [hi]
theorem I_smul_skew_iff (A : Op H) : star (Complex.I•A)= -(Complex.I•A) ↔ star A=A := by
  constructor
  · intro h
    rw [star_smul,← neg_smul] at h
    have hI : star Complex.I= -Complex.I := by simp
    rw [hI,neg_smul,neg_smul,neg_inj] at h
    exact I_smul_cancel _ _ h
  · exact I_star_self A
theorem skew_containment_flip (A : Op H) :
    skewSet (H:=H)⊆jordanRange A ↔ selfSet (H:=H)⊆jordanRange (Complex.I•A) := by
  constructor
  · intro h S hS
    obtain ⟨T,hT⟩ := h (show (-Complex.I)•S∈skewSet from negI_star_self S hS)
    refine ⟨T,?_⟩
    rw [jordan_I_flip,hT,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  · intro h S hS
    obtain ⟨T,hT⟩ := h (show Complex.I•S∈selfSet from I_star_neg S hS)
    refine ⟨T,?_⟩
    rw [jordan_I_flip] at hT
    exact I_smul_cancel _ _ hT

/-- Full stated companion: containment of every skew-adjoint operator
holds exactly for self-adjoint invertible A. -/
theorem skew_containment_iff (A : Op H) :
    skewSet (H:=H)⊆jordanRange A ↔ star A=A ∧ IsUnit A := by
  rw [skew_containment_flip,self_containment_iff,I_smul_skew_iff,I_smul_unit_iff]
theorem skew_equality_iff (A : Op H) :
    jordanRange A=skewSet ↔ star A=A ∧ IsUnit A := by
  constructor
  · intro h; apply (skew_containment_iff A).mp; rw [h]
  · rintro ⟨hA,hAu⟩
    apply Set.Subset.antisymm
    · rintro S ⟨T,rfl⟩
      exact jordan_star_self A T hA
    · exact (skew_containment_iff A).mpr ⟨hA,hAu⟩
theorem no_proper_skew_containment (A : Op H) :
    ¬skewSet (H:=H) ⊂ jordanRange A := by
  intro h
  have he := (skew_equality_iff A).mpr ((skew_containment_iff A).mp h.1)
  exact h.2 he.le
end
end BD
