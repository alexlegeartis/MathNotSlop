import Sun
import NoSup
open Set Filter TopologicalSpace
open scoped OnePoint Topology
namespace VN
noncomputable section

/-- An actual positive, constant-preserving, strongly continuous real
contraction semigroup, with an actual norm-closed sun-dual submodule of its
continuous linear dual. The Banach-space quotient is isometric to ℝ. -/
theorem van_neerven_counterexample :
    ∃ (S : NNReal → E ℝ →L[ℝ] E ℝ) (U : Submodule ℝ (Dual ℝ)),
      (∀ f, S 0 f = f) ∧
      (∀ s t f, S (s+t) f = S s (S t f)) ∧
      (∀ t, ‖S t‖ ≤ 1) ∧
      (∀ t c, S t (ContinuousMap.const K c) = ContinuousMap.const K c) ∧
      (∀ t f, (∀ x : K, 0 ≤ f x) → ∀ x : K, 0 ≤ S t f x) ∧
      (∀ f, Continuous (fun t => S t f)) ∧
      IsClosed (U : Set (Dual ℝ)) ∧
      (∀ μ : Dual ℝ, μ ∈ U ↔ Tendsto (fun t : NNReal => μ.comp (S t)) (𝓝 0) (𝓝 μ)) ∧
      Nonempty ((Dual ℝ ⧸ U) ≃ₗᵢ[ℝ] ℝ) := by
  refine ⟨T,Sun ℝ,T_zero,T_add,T_opNorm,T_const,?_,T_strong,sun_closed,mem_Sun,⟨quotientEquiv⟩⟩
  exact fun t f hf => T_pos t hf

/-- The nonzero separable alternative is literally realized. -/
theorem nonzero_separable_quotient :
    Nontrivial (Dual ℝ ⧸ Sun ℝ) ∧ SeparableSpace (Dual ℝ ⧸ Sun ℝ) := by
  let e := (quotientEquiv (𝕜:=ℝ))
  exact ⟨e.toEquiv.nontrivial, e.symm.surjective.denseRange.separableSpace e.symm.continuous⟩

/-- The same construction is valid over the complex field, where the
sun-dual quotient is isometric to ℂ. -/
theorem complex_companion :
    (∀ f : E ℂ, T 0 f = f) ∧
    (∀ s t (f : E ℂ), T (s+t) f = T s (T t f)) ∧
    (∀ t, ‖(T t : E ℂ →L[ℂ] E ℂ)‖ ≤ 1) ∧
    (∀ f : E ℂ, Continuous (fun t => T t f)) ∧
    (∀ t (c : ℂ), T t (ContinuousMap.const K c) = ContinuousMap.const K c) ∧
    (∀ μ : Dual ℂ, μ ∈ Sun ℂ ↔ SunCondition μ) ∧
    Nonempty ((Dual ℂ ⧸ Sun ℂ) ≃ₗᵢ[ℂ] ℂ) :=
  ⟨T_zero,T_add,T_opNorm,T_strong,T_const,mem_Sun,⟨quotientEquiv⟩⟩

#print axioms van_neerven_counterexample
#print axioms complex_companion
#print axioms nonzero_separable_quotient
#print axioms atomCoordinates_norm
#print axioms atomCoordinates_add
#print axioms atomCoordinates_smul
#print axioms fromAtoms_norm
#print axioms quotientEquiv
#print axioms sun_iff
#print axioms adj_cont_positive
#print axioms quotient_positive_zero
#print axioms even_no_sup
#print axioms even_partial_no_sup
#print axioms lattice_norm_mono

end
end VN
