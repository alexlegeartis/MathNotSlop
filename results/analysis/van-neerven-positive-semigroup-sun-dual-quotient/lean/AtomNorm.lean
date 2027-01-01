import Atomic
open Set Filter Finset
open scoped OnePoint Topology BigOperators
namespace VN
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]

def partialAtoms (μ : Dual 𝕜) (N : ℕ) : Dual 𝕜 :=
  mass μ • point ∞ + ∑ n ∈ range N, coeff μ n • point (↑n)

lemma partial_tendsto (μ : Dual 𝕜) : Tendsto (partialAtoms μ) atTop (𝓝 μ) := by
  have H := (atomic_summable μ).hasSum.tendsto_sum_nat.const_add (mass μ • (point ∞ : Dual 𝕜))
  change Tendsto (partialAtoms μ) atTop (𝓝 (mass μ • point ∞ + atomic μ)) at H
  rw [← atomic_rep μ] at H
  exact H

lemma partial_norm (μ : Dual 𝕜) (N : ℕ) :
    ‖partialAtoms μ N‖ = ‖mass μ‖ + ∑ n ∈ range N, ‖coeff μ n‖ := by
  apply le_antisymm
  · unfold partialAtoms
    calc
      _ ≤ ‖mass μ • (point ∞ : Dual 𝕜)‖ + ‖∑ n ∈ range N, coeff μ n • point (↑n)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul,point_norm,mul_one]
        apply add_le_add_right
        simpa only [norm_smul,point_norm,mul_one] using
          norm_sum_le (range N) (fun n => coeff μ n • (point (↑n) : Dual 𝕜))
  · let f := prefixMap (fun n => phase (coeff μ n)) (phase (mass μ)) N
    have hf : ‖f‖ ≤ 1 :=
      prefixMap_norm_le _ _ _ (fun n _ => (phase_norm _).le) (phase_norm _).le
    have he : partialAtoms μ N f = (↑(‖mass μ‖ + ∑ n ∈ range N, ‖coeff μ n‖):𝕜) := by
      unfold partialAtoms
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
        point_apply,smul_eq_mul,f,prefix_inf,RCLike.ofReal_add,RCLike.ofReal_sum]
      congr 1
      · rw [mul_comm,phase_mul]
      · apply sum_congr rfl
        intro n hn
        rw [prefix_nat,if_pos (mem_range.mp hn),mul_comm,phase_mul]
    have h := (partialAtoms μ N).le_opNorm f
    rw [he,RCLike.norm_ofReal,abs_of_nonneg (by positivity)] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hf (norm_nonneg (partialAtoms μ N)))

/-- Total variation / ℓ¹ norm formula, obtained from finite phase tests and
norm convergence of the actual finite linear combinations. -/
theorem atomic_norm (μ : Dual 𝕜) :
    ‖μ‖ = ‖mass μ‖ + ∑' n, ‖coeff μ n‖ := by
  have h₁ := (partial_tendsto μ).norm
  have h₂ := (coeff_norm_summable μ).hasSum.tendsto_sum_nat.const_add ‖mass μ‖
  exact tendsto_nhds_unique h₁ (h₂.congr (fun n => (partial_norm μ n).symm))

def fromAtoms (aInf : 𝕜) (a : ℕ → 𝕜) : Dual 𝕜 :=
  aInf • point ∞ + ∑' n, a n • point (↑n)

lemma fromAtoms_summable {a : ℕ → 𝕜} (ha : Summable (fun n => ‖a n‖)) :
    Summable (fun n => a n • point (↑n) : ℕ → Dual 𝕜) := by
  apply Summable.of_norm_bounded ha
  intro n
  simp [norm_smul,point_norm]
lemma fromAtoms_apply (aInf : 𝕜) {a : ℕ → 𝕜} (ha : Summable (fun n => ‖a n‖)) (f : E 𝕜) :
    fromAtoms aInf a f = aInf*f ∞ + ∑' n, a n*f (↑n) := by
  have H := (ContinuousLinearMap.apply 𝕜 𝕜 f).map_tsum (fromAtoms_summable ha)
  unfold fromAtoms
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,point_apply,smul_eq_mul]
  congr 1

lemma coeff_fromAtoms (aInf : 𝕜) {a : ℕ → 𝕜} (ha : Summable (fun n => ‖a n‖)) (k : ℕ) :
    coeff (fromAtoms aInf a) k = a k := by
  rw [coeff,fromAtoms_apply _ ha,spike_inf,mul_zero,zero_add]
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

lemma mass_fromAtoms (aInf : 𝕜) {a : ℕ → 𝕜} (ha : Summable (fun n => ‖a n‖)) :
    mass (fromAtoms aInf a) = aInf := by
  rw [mass,fromAtoms_apply _ ha]
  simp only [ContinuousMap.one_apply,mul_one,coeff_fromAtoms _ ha]
  ring

/-- All ℓ¹ atomic data arise, with the exact sum norm. -/
theorem fromAtoms_norm (aInf : 𝕜) {a : ℕ → 𝕜} (ha : Summable (fun n => ‖a n‖)) :
    ‖fromAtoms aInf a‖ = ‖aInf‖ + ∑' n, ‖a n‖ := by
  rw [atomic_norm,mass_fromAtoms _ ha]
  simp only [coeff_fromAtoms _ ha]

/-- Concrete representation of ℓ¹ on {∞}∪ℕ as absolutely summable
coefficient sequences with their separate infinity coefficient. -/
abbrev AtomData (𝕜 : Type*) [RCLike 𝕜] :=
  {p : 𝕜 × (ℕ → 𝕜) // Summable (fun n => ‖p.2 n‖)}

def atomCoordinates : Dual 𝕜 ≃ AtomData 𝕜 where
  toFun μ := ⟨(mass μ,coeff μ),coeff_norm_summable μ⟩
  invFun p := fromAtoms p.1.1 p.1.2
  left_inv μ := (atomic_rep μ).symm
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact mass_fromAtoms _ p.2
    · funext n
      exact coeff_fromAtoms _ p.2 n

lemma atomCoordinates_norm (μ : Dual 𝕜) :
    ‖μ‖ = ‖(atomCoordinates μ).1.1‖ + ∑' n, ‖(atomCoordinates μ).1.2 n‖ := atomic_norm μ

lemma atomCoordinates_add (μ ν : Dual 𝕜) :
    mass (μ+ν) = mass μ + mass ν ∧
    ∀ n : ℕ, coeff (μ+ν) n = coeff μ n + coeff ν n := by
  exact ⟨(massCLM : Dual 𝕜 →L[𝕜] 𝕜).map_add μ ν, fun _ => rfl⟩

lemma atomCoordinates_smul (c : 𝕜) (μ : Dual 𝕜) :
    mass (c • μ) = c * mass μ ∧ ∀ n : ℕ, coeff (c • μ) n = c * coeff μ n := by
  exact ⟨(massCLM : Dual 𝕜 →L[𝕜] 𝕜).map_smul c μ, fun _ => rfl⟩

#print axioms atomCoordinates_add
#print axioms atomCoordinates_smul
#print axioms atomic_norm
#print axioms fromAtoms_norm
#print axioms atomCoordinates_norm
end
end VN
