import KoldobskyFinal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set
namespace KoldobskySplit

noncomputable def volumeRoot {d : ℕ} (K : Set (Fin d → ℝ)) : ℝ :=
  (volume K).toReal ^ ((d:ℝ)⁻¹)

theorem volumeRoot_nonneg {d : ℕ} (K : Set (Fin d → ℝ)) : 0 ≤ volumeRoot K :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

theorem volumeRoot_pow {d : ℕ} (hd : 0 < d) (K : Set (Fin d → ℝ)) :
    volumeRoot K ^ d = (volume K).toReal := by
  unfold volumeRoot
  rw [← Real.rpow_mul_natCast ENNReal.toReal_nonneg, inv_mul_cancel₀, Real.rpow_one]
  exact_mod_cast hd.ne'

theorem body_of_spanning {d : ℕ} (hd : 0 < d) (K : Set (Fin d → ℝ)) (hK : IsCompact K)
    (hC : Convex ℝ K) (hS : ∀ x ∈ K, -x ∈ K) (hspan : spansLattice K) :
    IsSymmetricBody K := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hspanK : Submodule.span ℝ K = ⊤ := by
    apply top_le_iff.mp
    conv_lhs => rw [← hspan]
    apply Submodule.span_mono
    rintro x ⟨z,hz,rfl⟩
    exact hz
  have hne : K.Nonempty := by
    by_contra! h
    rw [h, Submodule.span_empty] at hspanK
    exact bot_ne_top hspanK
  have h0 : (0 : Fin d → ℝ) ∈ K := by
    obtain ⟨x,hx⟩ := hne
    have H := hC hx (hS x hx) (a := (1/2:ℝ)) (b := (1/2:ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa using H
  refine ⟨hK,hC,hS,hC.interior_nonempty_iff_affineSpan_eq_top.2 ?_⟩
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    (hne.mono (subset_affineSpan ℝ K))).mp
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ h0]
  simpa using hspanK

theorem koldobsky_published_upper (I : PublishedInputs) : KoldobskyLinearUpper := by
  obtain ⟨C,hC,h⟩ := koldobsky_linear_upper I
  refine ⟨C,hC,?_⟩
  intro d hd K hk hc hs hspan M hm hM
  exact h d hd K (body_of_spanning (by omega) K hk hc hs hspan) hspan M hm hM

noncomputable def sectionCountReal {d : ℕ} (u : Fin d → ℝ) (K : Set (Fin d → ℝ)) : ℕ :=
  Nat.card {x : Fin d → ℤ // liftZ x ∈ K ∧ dotLin u (liftZ x) = 0}

theorem rational_section_agrees {d : ℕ} (u : Fin d → ℤ) (K : Set (Fin d → ℝ)) :
    sectionCountReal (liftZ u) K = sectionCount (dotLin u) K := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  have hc : dotLin (liftZ u) (liftZ x) = ((dotLin u x : ℤ) : ℝ) := by simp [liftZ]
  rw [hc, Int.cast_eq_zero]

def crossPolytope (d : ℕ) : Set (Fin d → ℝ) := {x | ∑ i, |x i| ≤ 1}

/-- Classical explicit crosspolytope example, see Alexander–Henk–Zvavitch §1
and Freyer–Henk §5. Its integer points are 0 and the signed coordinate vectors.
The section bound is for arbitrary real normals. -/
structure CrosspolytopeFacts where
  shape : ∀ d : ℕ, 2 ≤ d → IsSymmetricBody (crossPolytope d) ∧ spansLattice (crossPolytope d)
  vol : ∀ d : ℕ, 2 ≤ d → (volume (crossPolytope d)).toReal = (2:ℝ)^d/(d.factorial : ℝ)
  count : ∀ d : ℕ, 2 ≤ d → latticeCount (crossPolytope d) = 2*d+1
  section_bound : ∀ d : ℕ, 2 ≤ d → ∀ u : Fin d → ℝ, u ≠ 0 →
    sectionCountReal u (crossPolytope d) ≤ 2*d-1

theorem crosspolytope_root_bound (F : CrosspolytopeFacts) (d : ℕ) (hd : 2 ≤ d) :
    (d:ℝ)*volumeRoot (crossPolytope d) ≤ 2*Real.exp 1 := by
  let M := volumeRoot (crossPolytope d)
  have hM : 0 ≤ M := volumeRoot_nonneg _
  have hf : 0 < (d.factorial : ℝ) := by positivity
  have hV : (d.factorial:ℝ)*M^d = (2:ℝ)^d := by
    rw [volumeRoot_pow (by omega : 0 < d), F.vol d hd]
    field_simp
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (d:ℝ) (by positivity) d)
  rw [show (d:ℝ) = d*1 by ring, Real.exp_nat_mul] at h
  have hd0 : d ≠ 0 := by omega
  apply le_of_pow_le_pow_left₀ hd0 (by positivity)
  calc
    ((d:ℝ)*M)^d = (d:ℝ)^d * M^d := mul_pow _ _ _
    _ ≤ (Real.exp 1)^d * (d.factorial:ℝ) * M^d := by
      exact mul_le_mul_of_nonneg_right (by simpa using h) (by positivity)
    _ = _ := by
      rw [mul_assoc, hV, mul_pow]
      ring

theorem koldobsky_linear_lower (F : CrosspolytopeFacts) :
    ∀ d : ℕ, 2 ≤ d → ∃ K : Set (Fin d → ℝ), IsSymmetricBody K ∧ spansLattice K ∧
      ∀ u : Fin d → ℝ, u ≠ 0 →
        (1/(2*Real.exp 1):ℝ)*d * volumeRoot K * (sectionCountReal u K : ℝ) < (latticeCount K : ℝ) := by
  intro d hd
  refine ⟨crossPolytope d, (F.shape d hd).1, (F.shape d hd).2, ?_⟩
  intro u hu
  have hle : (1/(2*Real.exp 1):ℝ)*d*volumeRoot (crossPolytope d) ≤ 1 := by
    have H := (div_le_iff₀ (show 0 < 2*Real.exp 1 by positivity)).2
      (show (d:ℝ)*volumeRoot (crossPolytope d) ≤ 1*(2*Real.exp 1) by
        simpa using crosspolytope_root_bound F d hd)
    calc
      _ = ((d:ℝ)*volumeRoot (crossPolytope d))/(2*Real.exp 1) := by ring
      _ ≤ _ := H
  calc
    _ ≤ 1*(sectionCountReal u (crossPolytope d) : ℝ) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    _ < _ := by
      rw [one_mul]
      exact_mod_cast (F.section_bound d hd u hu).trans_lt (by rw [F.count d hd]; omega)

theorem koldobsky_discrete_slicing_theta (I : PublishedInputs) (F : CrosspolytopeFacts) :
    KoldobskyLinearUpper ∧
    ∀ d : ℕ, 2 ≤ d → ∃ K : Set (Fin d → ℝ), IsSymmetricBody K ∧ spansLattice K ∧
      ∀ u : Fin d → ℝ, u ≠ 0 →
        (1/(2*Real.exp 1):ℝ)*d * volumeRoot K * (sectionCountReal u K : ℝ) < (latticeCount K : ℝ) :=
  ⟨koldobsky_published_upper I, koldobsky_linear_lower F⟩

#print axioms koldobsky_discrete_slicing_theta
end KoldobskySplit
