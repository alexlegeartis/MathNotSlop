module

public import Weiss.Sequence

/-!
# Positivity, trace and the inverse square root

We use the defining diagonal-sum test for positive trace class operators, proving
the exact sum in every Hilbert basis. For (b) even the range inclusion fails.
-/

@[expose] public section
noncomputable section
open scoped lp InnerProductSpace
open InnerProductSpace

namespace Weiss

lemma diag_positive (d : ℕ → ℝ) {C : ℝ} (h : ∀ i, ‖d i‖ ≤ C)
    (hn : ∀ i, 0 ≤ d i) : (diag d h).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro x y
    change inner ℝ (diag d h x) y = inner ℝ x (diag d h y)
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun i => ?_
    simp only [diag_apply, Real.inner_apply]
    ring
  · intro x
    rw [lp.inner_eq_tsum]
    refine tsum_nonneg fun i => ?_
    simp only [diag_apply, Real.inner_apply]
    nlinarith [mul_nonneg (hn i) (sq_nonneg (x i))]

lemma L_positive : L.IsPositive := diag_positive a _ fun i => (a_pos i).le
lemma B_positive : B.IsPositive := L_positive.add (isPositive_rankOne_self (𝕜 := ℝ) b)

lemma strict_L (x : H) (hx : x ≠ 0) : 0 < inner ℝ (L x) x := by
  have he : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (lp.ext (funext h))
  obtain ⟨i, hi⟩ := he
  have hh : ∀ j, inner ℝ (L x j) (x j) = a j * x j ^ 2 := by
    intro j
    simp only [Real.inner_apply, L_apply]
    ring
  refine lt_of_lt_of_le ?_ (le_hasSum (lp.hasSum_inner (𝕜 := ℝ) (L x) x) i ?_)
  · rw [hh]
    exact mul_pos (a_pos _) (sq_pos_of_ne_zero hi)
  · intro j _
    rw [hh]
    exact mul_nonneg (a_pos j).le (sq_nonneg _)

lemma strict_B (x : H) (hx : x ≠ 0) : 0 < inner ℝ (B x) x := by
  rw [B, FunLike.coe_add, Pi.add_apply, inner_add_left]
  exact add_pos_of_pos_of_nonneg (strict_L x hx) ((isPositive_rankOne_self (𝕜 := ℝ) b).inner_nonneg_left _)

lemma injective_dense {T : H →L[ℝ] H} (hp : T.IsPositive)
    (h : ∀ x, x ≠ 0 → 0 < inner ℝ (T x) x) :
    Function.Injective T ∧ DenseRange T := by
  have hk : T.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have hl := h x hn
    change T x = 0 at hx
    simp [hx] at hl
  refine ⟨LinearMap.ker_eq_bot.mp hk, ?_⟩
  have hr : T.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure, T.orthogonal_range]
    exact (show T.adjoint = T from hp.isSelfAdjoint).symm ▸ hk
  intro x
  change x ∈ T.range.topologicalClosure
  rw [hr]
  trivial

lemma weighted_sum {𝕜 : Type} [RCLike 𝕜] (u : HilbertBasis ℕ 𝕜 ℓ²(ℕ, 𝕜)) :
    HasSum (fun k => ∑' i, a i * ‖u k i‖ ^ 2) 1 := by
  let f := fun i k => a i * ‖u k i‖ ^ 2
  have hf (i : ℕ) : HasSum (f i) (a i) := by
    simpa [f] using (coord_sum u i).mul_left (a i)
  have hs : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (a_pos p.1).le (sq_nonneg _))).2 ?_
    exact ⟨fun i => (hf i).summable, sum_a.summable.congr fun i => (hf i).tsum_eq.symm⟩
  refine hs.prod_symm.prod.hasSum_iff.mpr ?_
  change (∑' k, ∑' i, f i k) = 1
  rw [hs.tsum_comm]
  simp only [fun i => (hf i).tsum_eq, sum_a.tsum_eq]

lemma trace_B (u : HilbertBasis ℕ ℝ H) :
    HasSum (fun k => inner ℝ (B (u k)) (u k)) (1 + ‖b‖ ^ 2) := by
  refine ((weighted_sum u).add (u.hasSum_norm_inner_sq b)).congr_fun ?_
  intro k
  rw [B, FunLike.coe_add, Pi.add_apply, inner_add_left, rankOne_apply, real_inner_smul_left,
    real_inner_comm (u k) b, Real.norm_eq_abs, sq_abs, sq]
  congr 1
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp only [Real.inner_apply, Real.norm_eq_abs, sq_abs, L_apply]
  ring

lemma norm_add_bound {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

lemma L_basis (i : ℕ) : L (unitVec ℝ i) = a i • unitVec ℝ i := by
  ext j
  obtain rfl | h := eq_or_ne j i
  · rfl
  · simp [h]

lemma HS_B : Summable (fun i => ‖B (unitVec ℝ i)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => ?_) ((sum_a.summable.mul_left 2).add
      (((squares b).summable.mul_right (‖b‖ ^ 2)).mul_left 2))
  rw [B, FunLike.coe_add, Pi.add_apply, rankOne_apply, real_inner_comm, basis_inner, L_basis]
  refine (norm_add_bound _ _).trans ?_
  simp only [norm_smul, unitVec_norm, mul_one, mul_pow, Real.norm_of_nonneg (a_pos i).le]
  nlinarith [mul_nonneg (a_pos i).le (sub_nonneg.mpr (a_le i))]

def root : H →L[ℝ] H :=
  diag (fun i => Real.sqrt (a i)) (C := 1) fun i => by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (a_le i)

lemma root_positive : root.IsPositive := diag_positive _ _ fun _ => Real.sqrt_nonneg _

lemma root_sq : root ∘L root = L := by
  ext x i
  change Real.sqrt (a i) * (Real.sqrt (a i) * x i) = a i * x i
  rw [← mul_assoc, ← sq, Real.sq_sqrt (a_pos i).le]

theorem range_obstruction : B (unitVec ℝ 0) ∉ Set.range root := by
  rintro ⟨x, hx⟩
  apply harmonic (b 0 ^ 2) (sq_pos_of_pos (b_pos _))
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (squares x).summable
  have h := B_entry_le 0 i
  rw [← hx] at h
  change b 0 * b i ≤ Real.sqrt (a i) * x i at h
  have hh := pow_le_pow_left₀ (mul_pos (b_pos 0) (b_pos i)).le h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (a_pos i).le, b_sq i] at hh
  rw [Real.norm_eq_abs, sq_abs]
  apply le_of_mul_le_mul_left _ (a_pos i)
  convert hh using 1
  ring

end Weiss
