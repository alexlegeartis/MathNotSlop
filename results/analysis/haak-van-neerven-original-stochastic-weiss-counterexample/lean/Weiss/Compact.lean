module

public import Weiss.Hypotheses

/-!
# Hilbert–Schmidt compactness

The resolvent family is the continuous image of a pair of relatively compact
vector families. Uniform bounds on the square tails give compactness.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped lp InnerProductSpace

namespace Weiss

def tail (x : HC) (N : ℕ) := ∑' i, ‖x (i + N)‖ ^ 2

def insertC (i : ℕ) : ℂ →L[ℂ] HC := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i

def truncate (N : ℕ) (x : ℕ → ℂ) : HC := ∑ i ∈ Finset.range N, insertC i (x i)

lemma trunc_error (N : ℕ) (x : HC) : dist x (truncate N x) ^ 2 = tail x N := by
  rw [dist_eq_norm, tail]
  have hh := (squares x).summable.sum_add_tsum_nat_add N
  rw [(squares x).tsum_eq] at hh
  rw [eq_sub_of_add_eq' hh]
  simpa [truncate, insertC] using lp.norm_compl_sum_single (by simp) x (Finset.range N)

lemma compact_of_tails {F : Right → HC} {g : ℕ → ℝ}
    (hb : ∀ z N, tail (F z) N ≤ g N) (hg : Tendsto g atTop (𝓝 0)) :
    IsCompact (closure (Set.range F)) := by
  have hc : IsCompact {x : ℕ → ℂ | ∀ i, x i ∈ Metric.closedBall 0 (Real.sqrt (g 0))} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have ht (N) : Continuous (truncate N) :=
    continuous_finsetSum _ (fun i _ => (insertC i).continuous.comp (continuous_apply _))
  suffices TotallyBounded (Set.range F) from
    this.closure.isCompact_of_isComplete isClosed_closure.isComplete
  apply Metric.totallyBounded_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := (hg.eventually (gt_mem_nhds (show 0 < (ε/2)^2 by positivity))).exists
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.mp (hc.image (ht N)).totallyBounded
    (ε/2) (by positivity)
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hmem : ∀ i, F z i ∈ Metric.closedBall 0 (Real.sqrt (g 0)) := by
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    refine (coord_bound _ _).trans ?_
    simpa [tail, (squares (F z)).tsum_eq] using hb z 0
  obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (hcov ⟨⇑(F z), hmem, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  rw [Metric.mem_ball] at hdist ⊢
  have ha : dist (F z) (truncate N (F z)) ^ 2 < (ε/2)^2 := by
    rw [trunc_error]
    exact (hb z N).trans_lt hN
  nlinarith [dist_triangle (F z) (truncate N (F z)) y, dist_nonneg (x := F z)
    (y := truncate N (F z))]

def q (z : Right) := scaled z b

lemma q_tail (z : Right) (N : ℕ) : tail (q z) N ≤ 4 / ((N : ℝ)+1) := by
  refine Real.tsum_le_of_sum_range_le (fun i => sq_nonneg _) fun M => ?_
  have hs := s_pos z
  have hgap := gap_sum hs (N+M)
  rw [Finset.sum_range_add] at hgap
  have hge : 0 ≤ ∑ i ∈ Finset.range N, gap ‖z.val‖ i :=
    Finset.sum_nonneg (fun i _ => gap_nonneg hs i)
  calc
    _ ≤ ∑ i ∈ Finset.range M, 4 * gap ‖z.val‖ (N+i) / ((N : ℝ)+1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.add_comm i N]
      exact (q_point z _).trans (div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) (gap_nonneg hs _)) (by positivity) (by simp))
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem q_compact : IsCompact (closure (Set.range q)) := by
  apply compact_of_tails q_tail
  simpa [div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4

def diagonalVec : H := vector a (by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) sum_a.summable
  rw [Real.norm_of_nonneg (a_pos i).le, sq]
  exact mul_le_of_le_one_left (a_pos i).le (a_le i))

def d (z : Right) := scaled z diagonalVec

lemma diag_entry (z : Right) (i : ℕ) : ‖d z i‖ ^ 2 ≤ a i / 2 := by
  have hh := diag_point z (unitVec ℝ i) i
  rw [scaled_sq, L_apply, unitVec_self, mul_one, norm_one, one_pow, mul_one] at hh
  rw [d, scaled_sq]
  exact hh

lemma d_tail (z : Right) (N : ℕ) : tail (d z) N ≤ (1 - ∑ i ∈ Finset.range N, a i) / 2 := by
  have hh := sum_a.summable.sum_add_tsum_nat_add N
  rw [sum_a.tsum_eq] at hh
  rw [← eq_sub_of_add_eq' hh, ← tsum_div_const]
  have hs := (summable_nat_add_iff N).mpr sum_a.summable
  exact ((summable_nat_add_iff N).mpr (squares (d z)).summable).tsum_le_tsum
    (fun i => diag_entry z _) (hs.div_const 2)

theorem d_compact : IsCompact (closure (Set.range d)) := by
  apply compact_of_tails d_tail
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub sum_a.tendsto_sum_nat).div_const 2

/-- The column realization of Hilbert–Schmidt operators on a space with
a specified countable Hilbert basis. -/
abbrev HS := ℓ²(ℕ, HC)

def diagonalHS : HC →L[ℂ] HS :=
  lp.mapCLM 2 insertC zero_le_one (fun i => by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [insertC, lp.norm_single (show (0 : ENNReal) < 2 by simp)])

def rankHS : HC →L[ℝ] HS :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun i => b i • y, (memℓp_gen_iff (by simp)).mpr (by
        simpa [norm_smul, mul_pow] using (squares b).summable.mul_right (‖y‖^2))⟩
      map_add' := by intros; apply lp.ext; funext i; exact smul_add _ _ _
      map_smul' := by intros; apply lp.ext; funext i; exact smul_comm _ _ _ }
    ‖b‖ (fun y => by
      let v : HS := ⟨fun i => b i • y, (memℓp_gen_iff (by simp)).mpr (by
        simpa [norm_smul, mul_pow] using (squares b).summable.mul_right (‖y‖^2))⟩
      change ‖v‖ ≤ ‖b‖ * ‖y‖
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      have h : HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by simpa using lp.hasSum_norm (by simp) v
      apply le_of_eq
      refine h.unique (((squares b).mul_right (‖y‖^2)).congr_fun ?_)
      intro i
      change ‖b i • y‖ ^ 2 = _
      rw [norm_smul, mul_pow])

def columns (z : Right) : HS := diagonalHS (d z) + rankHS (q z)

theorem columns_apply (z : Right) (j : ℕ) : columns z j = T z (unitVec ℝ j) := by
  change insertC j (d z j) + b j • q z = scaled z (B (unitVec ℝ j))
  rw [B, FunLike.coe_add, Pi.add_apply, InnerProductSpace.rankOne_apply, real_inner_comm,
    basis_inner, map_add, map_smul]
  congr 1
  ext i
  obtain rfl | hij := eq_or_ne i j
  · simp [insertC, d, scaled_apply, L_apply]
    exact Or.inl (Or.inl rfl)
  · simp [insertC, lp.single_apply_ne _ _ _ hij, scaled_apply, hij]

theorem compact_HS : IsCompact (closure (Set.range columns)) := by
  have hc : Continuous (fun x : HC × HC => diagonalHS x.1 + rankHS x.2) := by fun_prop
  refine ((d_compact.prod q_compact).image hc).closure_of_subset ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨(d z, q z), ⟨subset_closure ⟨z,rfl⟩, subset_closure ⟨z,rfl⟩⟩, rfl⟩

end Weiss
