import Semigroup
open Set Filter Finset
open scoped OnePoint Topology
namespace VN
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]

lemma qTime_cont : Continuous (fun t : NNReal => (qTime t:ℝ)) :=
  Real.continuous_exp.comp (NNReal.continuous_coe.neg)
lemma qTime_pow_cont (N : ℕ) : Continuous (fun t : NNReal => (((qTime t:ℝ)^N:ℝ):𝕜)) :=
  RCLike.continuous_ofReal.comp (qTime_cont.pow N)

lemma tail_cont (N : ℕ) : Continuous (fun t : NNReal => T t (tail N : E 𝕜)) := by
  simp_rw [T_tail]
  exact (qTime_pow_cont (𝕜:=𝕜) N).smul (continuous_const : Continuous (fun _ : NNReal => (tail N : E 𝕜)))

lemma spike_cont (N : ℕ) : Continuous (fun t : NNReal => T t (spike N : E 𝕜)) := by
  simp_rw [spike,map_sub]
  exact (tail_cont N).sub (tail_cont (N+1))

lemma cut_cont (N : ℕ) (f : E 𝕜) : Continuous (fun t : NNReal => T t (cut N f)) := by
  simp_rw [cut_eq_sum,map_add,map_sum,map_smul]
  exact (continuous_finsetSum _ (fun n _ => (spike_cont n).const_smul (f (↑n)))).add
    ((tail_cont N).const_smul (f ∞))

lemma T_dist (t : NNReal) (f g : E 𝕜) : dist (T t f) (T t g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact T_contract t _

/-- Strong continuity at every time, including zero, by the density of the
actual eventually-constant continuous functions and uniform contractivity. -/
theorem T_strong (f : E 𝕜) : Continuous (fun t : NNReal => T t f) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (cut_tendsto f) (ε/3) (by linarith)
  have hc := hN N le_rfl
  obtain ⟨δ,hδ,ht⟩ := Metric.continuous_iff.mp (cut_cont N f) t (ε/3) (by linarith)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  have ha := T_dist s f (cut N f)
  have hb := T_dist t (cut N f) f
  have hd := ht s hs
  rw [dist_comm f (cut N f)] at ha
  have h₁ := dist_triangle (T s f) (T s (cut N f)) (T t f)
  have h₂ := dist_triangle (T s (cut N f)) (T t (cut N f)) (T t f)
  linarith

/- The adjoint truly acts on the continuous linear dual, by composition. -/
def adj (t : NNReal) (μ : Dual 𝕜) : Dual 𝕜 := μ.comp (T t)
@[simp] lemma adj_apply (t : NNReal) (μ : Dual 𝕜) (f : E 𝕜) : adj t μ f = μ (T t f) := rfl
lemma adj_zero (μ : Dual 𝕜) : adj 0 μ = μ := by
  ext f; simp [T_zero]
lemma adj_add_time (s t : NNReal) (μ : Dual 𝕜) : adj (s+t) μ = adj t (adj s μ) := by
  ext f
  simp [T_add]
lemma adj_add (t : NNReal) (μ ν : Dual 𝕜) : adj t (μ+ν) = adj t μ+adj t ν := by ext f; rfl
lemma adj_smul (t : NNReal) (c : 𝕜) (μ : Dual 𝕜) : adj t (c • μ) = c • adj t μ := by ext f; rfl
lemma adj_sub (t : NNReal) (μ ν : Dual 𝕜) : adj t (μ-ν) = adj t μ-adj t ν := by ext f; rfl
lemma adj_contract (t : NNReal) (μ : Dual 𝕜) : ‖adj t μ‖ ≤ ‖μ‖ := by
  exact ((μ.opNorm_comp_le (T t)).trans (mul_le_mul_of_nonneg_left (T_opNorm t) (norm_nonneg _))).trans_eq (mul_one _)
lemma adj_dist (t : NNReal) (μ ν : Dual 𝕜) : dist (adj t μ) (adj t ν) ≤ dist μ ν := by
  rw [dist_eq_norm,dist_eq_norm,← adj_sub]
  exact adj_contract _ _

lemma adj_point_formula (t : NNReal) (n : ℕ) :
    adj t (point (↑n) : Dual 𝕜) =
      (∑ k ∈ range n, ((weight (qTime t:ℝ) k:ℝ):𝕜) • point (↑k)) +
        (((qTime t:ℝ)^n:ℝ):𝕜) • point (↑n) := by
  ext f
  change V (qTime t:ℝ) f n = _
  simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    point_apply,smul_eq_mul] using V_formula (qTime t:ℝ) f n

lemma weight_cont (n : ℕ) :
    Continuous (fun t : NNReal => ((weight (qTime t:ℝ) n:ℝ):𝕜)) :=
  RCLike.continuous_ofReal.comp ((qTime_cont.pow n).sub (qTime_cont.pow (n+1)))

lemma point_cont (n : ℕ) : Continuous (fun t : NNReal => adj t (point (↑n) : Dual 𝕜)) := by
  simp_rw [adj_point_formula]
  have hsum : Continuous (fun t : NNReal => ∑ k ∈ range n, ((weight (qTime t:ℝ) k:ℝ):𝕜) • (point (↑k) : Dual 𝕜)) := by
    apply continuous_finsetSum
    intro k hk
    exact (weight_cont (𝕜:=𝕜) k).smul (continuous_const : Continuous (fun _ : NNReal => (point (↑k) : Dual 𝕜)))
  have htail : Continuous (fun t : NNReal => (((qTime t:ℝ)^n:ℝ):𝕜) • (point (↑n) : Dual 𝕜)) :=
    (qTime_pow_cont (𝕜:=𝕜) n).smul (continuous_const : Continuous (fun _ : NNReal => (point (↑n) : Dual 𝕜)))
  exact hsum.add htail

/-- Uniformly contractive adjoints preserve norm limits of vectors with
continuous orbits; this will apply to the summable finite evaluations. -/
lemma adj_cont_limit {μ : Dual 𝕜} {μn : ℕ → Dual 𝕜}
    (hμ : Tendsto μn atTop (𝓝 μ)) (hn : ∀ n, Continuous (fun t : NNReal => adj t (μn n))) :
    Continuous (fun t : NNReal => adj t μ) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hμ (ε/3) (by linarith)
  have hc := hN N le_rfl
  obtain ⟨δ,hδ,ht⟩ := Metric.continuous_iff.mp (hn N) t (ε/3) (by linarith)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  have ha := adj_dist s μ (μn N)
  have hb := adj_dist t (μn N) μ
  have hd := ht s hs
  rw [dist_comm μ (μn N)] at ha
  have h₁ := dist_triangle (adj s μ) (adj s (μn N)) (adj t μ)
  have h₂ := dist_triangle (adj s (μn N)) (adj t (μn N)) (adj t μ)
  linarith

#print axioms T_strong
#print axioms point_cont
#print axioms adj_cont_limit
end
end VN
