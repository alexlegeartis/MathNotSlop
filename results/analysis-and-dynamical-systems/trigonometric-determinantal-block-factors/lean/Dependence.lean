module
public import Determinantal
@[expose] public section
open scoped ENNReal Matrix
open MeasureTheory Set Matrix
namespace TDBF
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type*}

/-- Determinantal all-one moments factor when all cross-kernel entries
vanish. By the finite inclusion-exclusion characterization this is
independence of the two collections of binary variables. -/
theorem dpp_separated_moments (X : I→Ω→Bool) (K : I→I→ℂ)
    (hD : DPP μ X K) {a b : ℕ} (e : Fin a→I) (f : Fin b→I)
    (he : Function.Injective e) (hf : Function.Injective f)
    (hd : ∀ i j,e i≠f j) (hK : ∀ i j,K (e i) (f j)=0 ∧ K (f j) (e i)=0) :
    μ.real {ω | (∀ i,X (e i) ω=true) ∧ (∀ j,X (f j) ω=true)} =
      μ.real {ω | ∀ i,X (e i) ω=true} * μ.real {ω | ∀ j,X (f j) ω=true} := by
  let c : Fin a⊕Fin b→I := Sum.elim e f
  have hc : Function.Injective c := by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (he h)
    · exact False.elim (hd _ _ h)
    · exact False.elim (hd _ _ h.symm)
    · exact congrArg Sum.inr (hf h)
  let d : Fin (a+b)→I := c ∘ finSumFinEquiv.symm
  have hD' := hD (a+b) d (hc.comp finSumFinEquiv.symm.injective)
  have heq : {ω | ∀ i : Fin (a+b), X (d i) ω=true} =
      {ω | (∀ i,X (e i) ω=true) ∧ (∀ j,X (f j) ω=true)} := by
    ext ω
    constructor
    · intro h
      constructor
      · intro i
        simpa [d,c] using h (finSumFinEquiv (.inl i))
      · intro j
        simpa [d,c] using h (finSumFinEquiv (.inr j))
    · intro h i
      obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
      cases j with
      | inl i => simpa [d,c] using h.1 i
      | inr j => simpa [d,c] using h.2 j
  rw [heq] at hD'
  let M := Matrix.fromBlocks (Matrix.of fun i j=>K (e i) (e j))
      (0 : Matrix (Fin a) (Fin b) ℂ) (0 : Matrix (Fin b) (Fin a) ℂ)
      (Matrix.of fun i j=>K (f i) (f j))
  have hm : (Matrix.of fun i j : Fin (a+b)=>K (d i) (d j)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv M := by
    ext i j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> cases j <;> simp [Matrix.reindex_apply,d,c,M,hK]
  rw [hm,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁] at hD'
  rw [←hD a e he,←hD b f hf] at hD'
  exact_mod_cast hD'

theorem band_moments (k : ℕ) (X : ℤ→Ω→Bool) (hD : DPP μ X (kernel k))
    {a b : ℕ} (e : Fin a→ℤ) (f : Fin b→ℤ)
    (he : Function.Injective e) (hf : Function.Injective f)
    (hs : ∀ i j, ((2+k:ℕ):ℤ)<f j-e i ∨ f j-e i < -((2+k:ℕ):ℤ)) :
    μ.real {ω | (∀ i,X (e i) ω=true) ∧ (∀ j,X (f j) ω=true)} =
      μ.real {ω | ∀ i,X (e i) ω=true} * μ.real {ω | ∀ j,X (f j) ω=true} := by
  apply dpp_separated_moments X (kernel k) hD e f he hf
  · intro i j h
    have hh := hs i j
    rw [h,sub_self] at hh
    omega
  · intro i j
    have hh := hs i j
    constructor
    · simp [kernel,corr_band _ _ _ hh]
    · have hhh : ((2+k:ℕ):ℤ)<e i-f j ∨ e i-f j < -((2+k:ℕ):ℤ) := by omega
      simp [kernel,corr_band _ _ _ hhh]

#print axioms TDBF.dpp_separated_moments
#print axioms TDBF.band_moments
end TDBF
