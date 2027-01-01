import SineGauge
open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Set Finset
namespace MS
noncomputable section
variable {n : ℕ} (prior : SpanningInput) (D : AngularData n)

include prior in
theorem mixed_basis_eq (hn : 0<n) (b c : OrthonormalBasis (Fin n) ℝ (E n)) (r : ℕ) (j : ℕ→ℕ)
    (hj : ∀ i∈range r,0<j i) : mixedBasis D b r j=mixedBasis D c r j := by
  let c₀ : Fin n := ⟨0,hn⟩
  obtain ⟨m,G,R,hR,hG,hW,hquad⟩ := D.wick r j hj
  have hw (b : OrthonormalBasis (Fin n) ℝ (E n)) := wick_weighted D (fun k=>(hG k).1) hW (fun _=>1) b (fun _=>c₀)
  have he (b : OrthonormalBasis (Fin n) ℝ (E n)) :
      mixedBasis D b r j = ∫ x : U n,∏ i∈range r,finitePower (fun _=>1) b (j i) (x:E n) ∂D.σ := by simp [mixedBasis,basis_finitePower]
  have hb (b : OrthonormalBasis (Fin n) ℝ (E n)) : FiniteIso (fun _=>1) b := by intro x; simpa using b.sum_sq_inner_left x
  have h (b c : OrthonormalBasis (Fin n) ℝ (E n)) : mixedBasis D b r j≤mixedBasis D c r j := by
    refine le_of_mul_le_mul_left ?_ hR
    rw [he b,he c,hw b,hw c]
    apply sum_le_sum; intro k hk
    exact weighted_graph_compare prior _ _ (fun _=>by norm_num) b.norm_eq_one (hb b) c _ (hG k).2 _ _
  exact le_antisymm (h b c) (h c b)

variable (cub : CubatureInput) (B : SqrtSeries) (μ : Measure (U n)) [IsFiniteMeasure μ]
variable (hi : IsoMeasure μ) (hn : 0<n) (b : OrthonormalBasis (Fin n) ℝ (E n))
include prior cub hi hn in
lemma actual_mix_cmp : MixCmp D.σ (AF μ) (BF b) :=
  fun r j=>mixed_compare prior cub D μ hi hn b r (fun i=>j i+1) (by intro i hi; omega)
include prior cub hi hn in
lemma actual_strict (hc : ¬IsCross μ) : (∫ x,AF μ 1 x^2 ∂D.σ)<∫ x,BF b 1 x^2 ∂D.σ := by
  simpa [mixedPower,mixedBasis,prod_range_succ,pow_two,AF,BF] using
    mixed_strict_two prior cub D μ hi hn b (fourth_lt_of_not_cross μ cub hi hc)
include prior cub hi hn in
theorem deficit_cmp (m : ℕ) :
    (∫ x,total B (AF μ) x^m ∂D.σ) ≤ ∫ x,total B (BF b) x^m ∂D.σ := by
  letI := D.prob
  exact total_pow_cmp D.σ B _ _ (AF_zero μ) (AF_one μ hi) (AF_cont cub μ)
    (BF_zero b) (BF_one b) (BF_cont b) (actual_mix_cmp prior D cub μ hi hn b) m
include prior cub hi hn in
theorem deficit_strict (hc : ¬IsCross μ) :
    (∫ x,total B (AF μ) x^2 ∂D.σ)< ∫ x,total B (BF b) x^2 ∂D.σ := by
  letI := D.prob
  exact total_pow_two_strict D.σ B _ _ (AF_zero μ) (AF_one μ hi) (AF_cont cub μ)
    (BF_zero b) (BF_one b) (BF_cont b) (actual_mix_cmp prior D cub μ hi hn b) (actual_strict prior D cub μ hi hn b hc)

include prior hn in
lemma basis_deficits_eq (c : OrthonormalBasis (Fin n) ℝ (E n)) (m : ℕ) :
    (∫ x,total B (BF c) x^m ∂D.σ)= ∫ x,total B (BF b) x^m ∂D.σ := by
  letI := D.prob
  have h (b c : OrthonormalBasis (Fin n) ℝ (E n)) :
      (∫ x,total B (BF c) x^m ∂D.σ)≤ ∫ x,total B (BF b) x^m ∂D.σ := by
    apply total_pow_cmp D.σ B _ _ (BF_zero c) (BF_one c) (BF_cont c) (BF_zero b) (BF_one b) (BF_cont b) _ m
    intro r j
    exact (mixed_basis_eq prior D hn c b r (fun i=>j i+1) (by intro i hi; omega)).le
  exact le_antisymm (h b c) (h c b)

include prior hi hn in
theorem deficit_eq_cross (hc : IsCross μ) (m : ℕ) :
    (∫ x,total B (AF μ) x^m ∂D.σ)= ∫ x,total B (BF b) x^m ∂D.σ := by
  obtain ⟨c,hc⟩ := hc
  have he : AF μ=BF c := by funext k x; exact cross_power μ hi hc _ _
  rw [he]
  exact basis_deficits_eq prior D B hn b c m

end
end MS
