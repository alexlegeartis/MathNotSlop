import Dual
import Mathlib.Tactic.Ring
namespace BMR
open Complex
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X]

lemma rankFamily_semigroup (R : Submodule ℝ X) : IsSemigroup (rankFamily R) := by
  refine ⟨⟨0,⟨0,R.zero_mem,0,by simp [realDual],by ext x; simp⟩⟩,?_⟩
  rintro A ⟨r,hr,f,hf,rfl⟩ B ⟨s,hs,g,hg,rfl⟩
  refine ⟨f s • r,real_smul_mem hr (hf s hs),g,hg,?_⟩
  ext x
  simp [ContinuousLinearMap.mul_apply,map_smul,smul_smul,mul_comm]

lemma rankFamily_invariant (R : Submodule ℝ X) : InvReal (rankFamily R) R := by
  rintro A ⟨r,hr,f,hf,rfl⟩ x hx
  exact real_smul_mem hr (hf x hx)

lemma rankFamily_rank (R : Submodule ℝ X) {A : Operator X} (hA : A∈rankFamily R) : RankLEOne A := by
  rcases hA with ⟨r,hr,f,hf,rfl⟩
  refine ⟨r,?_⟩
  rintro y ⟨x,rfl⟩
  exact (Submodule.span ℂ {r}).smul_mem (f x) (Submodule.subset_span (by simp))

lemma rankFamily_irreducible {R : Submodule ℝ X} (h : WeakRealForm R) :
    Irreducible (rankFamily R) := by
  intro M hm hi
  by_cases hM : M=⊥
  · exact Or.inl hM
  · apply Or.inr
    obtain ⟨x,hx,hxn⟩ := (M.ne_bot_iff).mp hM
    obtain ⟨f,hf,hfn⟩ := dual_separates h.closed h.sep hxn
    have H (r : X) (hr : r∈R) : r∈M := by
      have hh := hi (rankOp r f) ⟨r,hr,f,hf,rfl⟩ x hx
      have hh' := M.smul_mem (f x)⁻¹ hh
      simpa [rankOp_apply,smul_smul,hfn] using hh'
    have hmix : mix R ⊆ (M : Set X) := by
      rintro z ⟨u,hu,v,hv,rfl⟩
      exact M.add_mem (H u hu) (M.smul_mem I (H v hv))
    have hh := closure_minimal hmix hm
    rw [h.dense.closure_eq] at hh
    exact Submodule.eq_top_iff'.mpr fun y => hh (Set.mem_univ y)

/-- Every nonzero invariant real subspace that separates its imaginary
translate is exactly a nonzero complex scalar multiple of R, whether or
not it was assumed closed. -/
lemma rankFamily_rigid [Nontrivial X] {R S : Submodule ℝ X} (h : WeakRealForm R)
    (hS : InvReal (rankFamily R) S) (hsep : Separating S)
    (hnon : ∃ x∈S, x≠0) :
    ∃ c : ℂ, c≠0 ∧ ∀ x, x∈S ↔ c⁻¹ • x∈R := by
  obtain ⟨s0,hs0,hne⟩ := hnon
  obtain ⟨f0,hf0,hf0n⟩ := dual_separates h.closed h.sep hne
  let c := f0 s0
  have hc : c≠0 := hf0n
  have H (r : X) (hr : r∈R) : c • r ∈ S := hS (rankOp r f0) ⟨r,hr,f0,hf0,rfl⟩ s0 hs0
  obtain ⟨r0,hr0,hr0n⟩ := weak_nonzero h
  refine ⟨c,hc,fun x => ⟨?_,?_⟩⟩
  · intro hx
    apply (dual_exact h.closed _).mpr
    intro f hf
    let z := c⁻¹ * f x
    have hz : z*c=f x := by dsimp [z]; field_simp
    have hZ : z.im=0 := by
      by_contra hzn
      have H1 : f x • r0 ∈ S := hS (rankOp r0 f) ⟨r0,hr0,f,hf,rfl⟩ x hx
      have H2 : c • r0 ∈ S := H r0 hr0
      have Hscalar : f x = (z.re:ℂ)*c + (z.im:ℂ)*I*c := by
        calc
          f x = z*c := hz.symm
          _ = ((z.re:ℂ)+(z.im:ℂ)*I)*c := by rw [re_add_im]
          _ = _ := by ring
      have Hv : f x • r0 = z.re • (c • r0) + z.im • (I • (c • r0)) := by
        rw [Hscalar,add_smul]
        simp only [real_smul_complex,smul_smul,mul_assoc]
      have HS := S.sub_mem H1 (S.smul_mem z.re H2)
      rw [Hv,add_sub_cancel_left] at HS
      have HI := S.smul_mem (z.im)⁻¹ HS
      rw [smul_smul,inv_mul_cancel₀ hzn,one_smul] at HI
      exact (smul_ne_zero hc hr0n) (hsep _ H2 HI)
    simpa [map_smul,smul_eq_mul,z] using hZ
  · intro hx
    have HH := H (c⁻¹ • x) hx
    simpa [smul_smul,hc] using HH
end
end BMR
