import Blocks
import Small
import ArrivalLimits
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section

def fresh (δ : ℝ) (N : ℕ) : Set Ω := {ω | ∀ k, |gamma ω k-k| ≤ δ/2*((N:ℝ)+k)}
lemma fresh_meas (δ : ℝ) (N : ℕ) : MeasurableSet (fresh δ N) := by
  have E : fresh δ N = ⋂ k : ℕ, {ω : Ω | |gamma ω k-k| ≤ δ/2*((N:ℝ)+k)} := by ext ω; simp [fresh]
  rw [E]
  exact MeasurableSet.iInter fun k => measurableSet_le (continuous_abs.measurable.comp ((gamma_meas k).sub_const (k:ℝ))) measurable_const
lemma fresh_pos {δ : ℝ} (hd : 0 < δ) : ∃ N : ℕ, 0 < μ (fresh δ N) := by
  have h : ∀ᵐ ω ∂μ, ω ∈ ⋃ N, fresh δ N := by
    filter_upwards [law_slln] with ω hw
    obtain ⟨N,hN⟩ := (small_fresh hd hw).exists
    exact Set.mem_iUnion.mpr ⟨N,hN⟩
  have H : (⋃ N, fresh δ N : Set Ω) =ᵐ[μ] univ := h.mono fun ω hw => propext (iff_of_true hw (mem_univ ω))
  have HU : μ (⋃ N, fresh δ N) = 1 := by rw [measure_congr H,measure_univ]
  by_contra! h
  have Z : ∀ N, μ (fresh δ N) = 0 := fun N => le_zero_iff.mp (h N)
  have := measure_iUnion_null Z
  rw [HU] at this
  exact one_ne_zero this

lemma pre_error {ω : Ω} {δ : ℝ} {j N : ℕ} (hj : j ≤ N)
    (hp : ∀ i < N, |ω i-1| ≤ δ/4) : |gamma ω j-j| ≤ (j:ℝ)*(δ/4) := by
  have H := (Finset.abs_sum_le_sum_abs (fun i => ω i-1) (Finset.range j)).trans
    (Finset.sum_le_sum (fun i hi => hp i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)))
  simpa [gamma,Finset.sum_sub_distrib] using H

lemma small_ratio {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/2) :
    0 < μ {ω : Ω | ∀ j : ℕ, 0 < j → |gamma ω j/j-1| ≤ δ} := by
  obtain ⟨N,hN⟩ := fresh_pos (δ := δ) hd
  let a := fun _ : ℕ => 1-δ/4
  let b := fun _ : ℕ => 1+δ/4
  let A := prefixEvent N a b
  let B := (fun (ω : Ω) i => ω (N+i)) ⁻¹' fresh δ N
  have hp : 0 < μ A := prefix_prob N a b (fun _ _ => by dsimp [a]; linarith) (fun _ _ => by dsimp [a,b]; linarith)
  have hAB : μ (A∩B) = μ A*μ (fresh δ N) := prefix_tail N a b (fresh_meas δ N)
  have hc : 0 < μ (A∩B) := by rw [hAB]; exact pos_iff_ne_zero.mpr (mul_ne_zero hp.ne' hN.ne')
  apply hc.trans_le (measure_mono ?_)
  intro ω hω
  intro j hj
  have hpre : ∀ i < N, |ω i-1|≤δ/4 := by
    intro i hi
    have H := hω.1 i hi
    change 1-δ/4 < ω i ∧ ω i ≤ 1+δ/4 at H
    exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
  have H : |gamma ω j-j| ≤ δ*(j:ℝ) := by
    by_cases h : j ≤ N
    · have h' := pre_error h hpre
      have jp : 0 ≤ (j:ℝ) := by positivity
      nlinarith
    · have E : j = N+(j-N) := by omega
      have H' := small_concat hd N (j-N) hpre (hω.2 (j-N))
      rw [← Nat.cast_add,← E] at H'
      exact H'
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [show gamma ω j/j-1 = (gamma ω j-(j:ℝ))/j by field_simp, abs_div, abs_of_nonneg jp.le, div_le_iff₀ jp]
  exact H

lemma small_log {η : ℝ} (hη : 0 < η) :
    0 < μ {ω : Ω | ∀ j : ℕ, 0 < j → |err (xarr ω) j| < η} := by
  obtain ⟨d,hd,hδ⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_log one_ne_zero) η hη
  let δ := min (d/2) (1/2)
  have dp : 0 < δ := lt_min (by positivity) (by norm_num)
  have dl : δ ≤ 1/2 := min_le_right ..
  have H := small_ratio dp dl
  apply H.trans_le (measure_mono ?_)
  intro ω hw j hj
  have B := hw j hj
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  have rpos : 0 < gamma ω j/j := by linarith [(abs_le.mp B).1]
  have gpos : 0 < gamma ω j := (div_pos_iff_of_pos_right jp).mp rpos
  have q : dist (gamma ω j/j) 1 < d := by rw [Real.dist_eq]; exact B.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have J := hδ q
  rw [Real.log_one, Real.dist_eq, sub_zero, Real.log_div gpos.ne' jp.ne'] at J
  unfold err xarr logRank
  rwa [abs_sub_comm]
end
end SP
