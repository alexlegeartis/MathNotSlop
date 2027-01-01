import Entropy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Set Filter Function ExpGrowth
open scoped Topology ENNReal
namespace DST
noncomputable section

-- Internal I-role draft coercion identity, checked within this module.
lemma spike_cast (k n : ℕ) (c : ℝ) :
    (((k : ℝ)*c : ℝ) : EReal) * (n:EReal) = ((k*n : ℕ) : EReal) * (c:EReal) := by
  have h : (k:ℝ) * c * (n:ℝ) = ((k*n:ℕ):ℝ) * c := by
    rw [Nat.cast_mul]
    ring
  simpa only [EReal.coe_mul,EReal.coe_natCast] using (congrArg (fun r : ℝ => (r:EReal)) h)

lemma log_two : ENNReal.log (2:ℝ≥0∞)=(Real.log 2:EReal) := by
  rw [ENNReal.log_pos_real (by norm_num) (by simp)]
  norm_num

/-- Superexponential spikes at unbounded times force infinite
upper exponential growth, without monotonicity of the spike times. -/
lemma expGrowth_top_of_spikes (u : ℕ→ℝ≥0∞) (n : ℕ→ℕ)
    (hn : ∀ k,k≤n k) (hp : ∀ k,0<n k)
    (h : ∀ k,(2:ℝ≥0∞)^(k*n k)≤u (n k)) : expGrowthSup u=⊤ := by
  apply top_le_iff.mp
  apply le_expGrowthSup_iff.mpr
  intro b hb
  apply frequently_atTop.mpr
  intro N
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k₀,hk₀⟩ := exists_nat_ge (b.toReal/Real.log 2)
  let k := N+k₀
  have hk : (k₀:ℝ)≤(k:ℝ) := by exact_mod_cast (Nat.le_add_left _ _)
  have hk' : b.toReal≤(k:ℝ)*Real.log 2 := by
    exact (div_le_iff₀ hlog).mp (hk₀.trans hk)
  have hb' : b≤(((k:ℝ)*Real.log 2 : ℝ):EReal) :=
    (EReal.le_coe_toReal hb.ne).trans (EReal.coe_le_coe_iff.mpr hk')
  refine ⟨n k,(Nat.le_add_right _ _).trans (hn k),le_trans ?_ (h k)⟩
  apply ENNReal.log_le_log_iff.mp
  rw [EReal.log_exp,ENNReal.log_pow,log_two]
  have H : b*(n k:EReal)≤(((k:ℝ)*Real.log 2 : ℝ):EReal)*(n k:EReal) := by
    gcongr
  apply H.trans_eq
  exact spike_cast k (n k) (Real.log 2)

lemma growth_top_of_sep_spikes {Z : Type*} [MetricSpace Z]
    (S : Z→Z) (K : Set Z) (ε : ℝ) (n : ℕ→ℕ)
    (hn : ∀ k,k≤n k) (hp : ∀ k,0<n k)
    (H : ∀ k,(2^(k*n k):ℕ∞)≤sepMax S K (n k) ε) : growth S K ε=⊤ := by
  apply expGrowth_top_of_spikes _ n hn hp
  intro k
  simpa using ENat.toENNReal_mono (H k)
#print axioms expGrowth_top_of_spikes
end
end DST
