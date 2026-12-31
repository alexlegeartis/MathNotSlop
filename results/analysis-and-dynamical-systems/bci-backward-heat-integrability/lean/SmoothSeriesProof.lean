import PacketSmooth
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
/-- Uniformly summable pointwise bounds preserve decay to zero on any filter. -/
theorem tendsto_series_zero {X Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
    {l : Filter X} {F : ℕ → X → Y} {v : ℕ → ℝ} (hv : Summable v)
    (hbound : ∀ i x, ‖F i x‖ ≤ v i)
    (hdec : ∀ i, Tendsto (F i) l (𝓝 0)) :
    Tendsto (fun x => ∑' i, F i x) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.1 hv.tendsto_sum_tsum_nat) (ε/2) (by positivity)).exists
  have heq := hv.sum_add_tsum_nat_add n
  have htail : ∑' i, v (i+n) < ε/2 := by
    rw [Real.dist_eq,abs_lt] at hn
    linarith only [hn.1,heq]
  have hfin : Tendsto (fun x => ∑ i ∈ Finset.range n, F i x) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range n) (fun i _ => hdec i)
  filter_upwards [(Metric.tendsto_nhds.1 hfin) (ε/2) (by positivity)] with x hx
  have hs : Summable fun i => ‖F i x‖ := hv.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hbound i x)
  have htailb : ‖∑' i, F (i+n) x‖ ≤ ∑' i, v (i+n) := by
    have hs' := (summable_nat_add_iff n).2 hs
    exact (norm_tsum_le_tsum_norm hs').trans
      (hs'.tsum_le_tsum (fun i => hbound (i+n) x) ((summable_nat_add_iff n).2 hv))
  rw [dist_zero_right] at hx ⊢
  rw [← hs.of_norm.sum_add_tsum_nat_add n]
  exact (norm_add_le _ _).trans_lt (by linarith only [hx,htailb,htail])
def sumBound (m k : ℕ) : ℝ := A k * (PB m*w k^m)
theorem sumBound_summable (m : ℕ) : Summable (sumBound m) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul (2*m) (r:=1) (by norm_num)
  have hshift := (summable_nat_add_iff 1).2 hs
  have heq : sumBound m = fun k => PB m * (((k+1:ℕ):ℝ)^(2*m) * Real.exp (-(1:ℝ)*((k+1:ℕ):ℝ))) := by
    funext k
    unfold sumBound A w N
    rw [pow_mul]
    push_cast
    simp only [neg_one_mul]
    ring
  rw [heq]
  exact hshift.mul_left _
theorem f_smooth (β b : ℝ) (k : ℕ) : ContDiff ℝ ⊤ (f β b k) := packet_smooth ..
theorem f_FDeriv_bound {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (m k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ m (f β b k) x‖ ≤ sumBound m k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact packet_deriv_bound (A_pos k).le (R_one hβ.le hb k) (w_one k) _ _ _
theorem f_FDeriv_decay (β b : ℝ) (m k : ℕ) :
    Tendsto (iteratedFDeriv ℝ m (f β b k)) (cocompact ℝ) (𝓝 0) := by
  have h := packet_deriv_decay (A k) (R_pos β b k) (w_pos k).le (c β b k) m
  apply squeeze_zero_norm (a := fun x => ‖iteratedDeriv m (f β b k) x‖)
    (fun x => (norm_iteratedFDeriv_eq_norm_iteratedDeriv).le)
  change Tendsto (fun x => ‖iteratedDeriv m (packet (A k) (R β b k) (w k) (c β b k)) x‖) (cocompact ℝ) (𝓝 0)
  simpa only [norm_zero] using h.norm
theorem g_smoothZero {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) : SmoothZero (g β b) := by
  have hsm : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f β b k) :=
    fun k => (f_smooth β b k).of_le le_top
  have hs : ∀ m : ℕ, (m : ℕ∞) ≤ ⊤ → Summable (sumBound m) := fun m _ => sumBound_summable m
  have hu : ∀ (m k : ℕ) (x : ℝ), (m : ℕ∞) ≤ ⊤ →
      ‖iteratedFDeriv ℝ m (f β b k) x‖ ≤ sumBound m k := fun m k x _ => f_FDeriv_bound hβ hb m k x
  constructor
  · exact contDiff_tsum hsm hs hu
  · intro m
    unfold g
    rw [iteratedFDeriv_tsum hsm hs hu le_top]
    exact tendsto_series_zero (sumBound_summable m) (fun k x => f_FDeriv_bound hβ hb m k x)
      (fun k => f_FDeriv_decay β b m k)
theorem gaus_smoothZero : SmoothZero Gaus := by
  refine ⟨gaus_smooth.of_le le_top,fun m => ?_⟩
  apply squeeze_zero_norm (a := fun x => ‖iteratedDeriv m Gaus x‖)
    (fun x => (norm_iteratedFDeriv_eq_norm_iteratedDeriv).le)
  simpa only [norm_zero] using (gaus_deriv_decay m).norm
end
end BCI
