import Abel.Observation
import Abel.Harmonic

/-!
# Harmonic means of Yosida approximants

We use the same finite convex combinations for every vector. Their weights
are proportional to 1/u for the integers m < u ≤ n.
-/

noncomputable section
open Filter Topology Finset

namespace Abel
namespace C0.Ray

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : C0 X} {a : ℝ}
  (P : S.Ray a) (C : S.graph →L[ℝ] Y)

def mean (x : X) (m n : ℕ) : S.graph :=
  (H n - H m)⁻¹ • ∑ i ∈ Ico m n, P.R (i + 1 : ℝ) x

lemma weights {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Ico m n, 1 / (i + 1 : ℝ) = H n - H m :=
  sum_Ico_eq_sub _ hmn

/-- Control the state and the observation of the very same mean. -/
lemma mean_bound (L : X →L[ℝ] Y) (x : X) {m n : ℕ} (hmn : m ≤ n)
    (hp : 0 < H n - H m) :
    ‖L (S.j (P.mean x m n) - x)‖ ≤
      (∑ i ∈ Ico m n, ‖L (P.err x (i + 1 : ℝ))‖ / (i + 1 : ℝ)) / (H n - H m) := by
  have h : (H n - H m) • L (S.j (P.mean x m n) - x) =
      ∑ i ∈ Ico m n, (1 / (i + 1 : ℝ)) • L (P.err x (i + 1 : ℝ)) := by
    rw [mean, map_sub, map_smul, map_smul, smul_sub, smul_inv_smul₀ hp.ne',
      map_sum, map_sum, ← weights hmn, sum_smul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [err, map_sub, map_smul, smul_sub, one_div,
      inv_smul_smul₀ (by positivity : (i + 1 : ℝ) ≠ 0)]
  rw [le_div_iff₀ hp, mul_comm, ← Real.norm_of_nonneg hp.le, ← norm_smul, h]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]

private lemma two_bounds {u s K δ v : ℝ} (hu : 1 ≤ u) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hv : v ≤ |s| * K) (hd : |s - u| * v ≤ |s| * δ) :
    v/u - δ/u ≤ 2*K + δ ∧ |s-u| * (v/u - δ/u) ≤ δ := by
  have hp : 0 < u := by linarith
  have hs : |s| ≤ |s-u| + u := by
    simpa [abs_of_pos hp] using abs_add_le (s-u) u
  have off : |s-u| * (v/u - δ/u) ≤ δ := by
    rw [← sub_div, ← mul_div_assoc, div_le_iff₀ hp]
    linarith only [hd, mul_le_mul_of_nonneg_right hs hδ]
  refine ⟨?_, off⟩
  rcases le_total |s-u| 1 with h|h
  · rw [← sub_div, div_le_iff₀ hp]
    have h' : |s| ≤ 2*u := by linarith
    linarith only [hv, hδ, mul_le_mul_of_nonneg_right h' hK, mul_nonneg hδ hp.le]
  · by_contra! H
    have h₀ : 0 ≤ v/u - δ/u := by linarith
    linarith only [off, H, hK, mul_le_mul_of_nonneg_right h h₀]

/-- The compact part is controlled by strong convergence in X. On the tail
the divided difference is small away from the diagonal, and the direct norm
estimate controls the one possible exceptional term. -/
lemma terms [CompleteSpace X] {x : X} (hx : x ∈ P.domain C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ u : ℝ in atTop, ∀ s, a ≤ s →
      ‖P.F C s (P.err x u)‖/u - δ/u ≤ D ∧
      |s-u| * (‖P.F C s (P.err x u)‖/u - δ/u) ≤ δ := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hy (δ/2) (by positivity))
  obtain ⟨K, hK, h⟩ := P.F_bound C
  have h0 := (P.strong x).norm
  rw [norm_zero] at h0
  have hc := h0.const_mul ((|a| + |b|) * K)
  rw [mul_zero] at hc
  refine ⟨2*K + δ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b, eventually_ge_atTop (1 : ℝ),
    h0.eventually (gt_mem_nhds zero_lt_one), hc.eventually (gt_mem_nhds hδ)]
      with u hu hbu hu₁ he hc'
  intro s hs
  rcases le_total s b with hsb|hsb
  · have hab : |s| ≤ |a| + |b| := abs_le.mpr (by
      constructor <;> linarith [abs_nonneg a, abs_nonneg b, le_abs_self b, neg_le_abs a])
    have hv := (h s hs (P.err x u)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hK) (norm_nonneg _))
    have hg := sub_nonpos.mpr (div_le_div_of_nonneg_right (hv.trans hc'.le)
      (show 0 ≤ u by linarith))
    exact ⟨hg.trans (by positivity), (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hg).trans hδ.le⟩
  · apply two_bounds hu₁ hK hδ.le
    · exact (h s hs (P.err x u)).trans (mul_le_of_le_one_right (by positivity) he.le)
    rw [P.difference C hs hu]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← dist_eq_norm]
    have h₁ := hb s hsb
    have h₂ := hb u hbu
    rw [dist_comm _ y] at h₂
    exact (dist_triangle _ y _).trans (by linarith)

variable [CompleteSpace X]

/-- The estimate holds for every sufficiently late block whose harmonic
mass is at least the mass of the omitted initial segment. -/
theorem estimate {x : X} (hx : x ∈ P.domain C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ n, m ≤ n → 2 * H m ≤ H n →
      P.abelNorm C (S.j (P.mean x m n) - x) ≤ 11 * δ := by
  obtain ⟨D, hD, hd⟩ := P.terms C hx hδ
  have he := (P.strong x).norm
  rw [norm_zero] at he
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hd.and (he.eventually (gt_mem_nhds hδ)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b),
    H_top.eventually (eventually_gt_atTop (D/δ))] with m hm hm'
  intro n hmn hn
  have h₁ : D < H m * δ := (div_lt_iff₀ hδ).mp hm'
  have h₂ : 0 < H m := (div_nonneg hD hδ.le).trans_lt hm'
  have hp : 0 < H n - H m := by linarith
  have hi (i : ℕ) (hi : i ∈ Ico m n) : b ≤ (i : ℝ) + 1 :=
    hm.trans ((Nat.cast_le.mpr (mem_Ico.mp hi).1).trans (le_add_of_nonneg_right zero_le_one))
  have hX : ‖S.j (P.mean x m n) - x‖ ≤ δ := by
    apply (P.mean_bound (ContinuousLinearMap.id ℝ X) x hmn hp).trans
    rw [div_le_iff₀ hp, ← weights hmn, mul_sum]
    apply sum_le_sum
    intro i ht
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hb _ (hi i ht)).2.le (by positivity)
  have hY : ∀ s, a ≤ s → ‖P.F C s (S.j (P.mean x m n) - x)‖ ≤ 10 * δ := by
    intro s hs
    apply (P.mean_bound (P.F C s) x hmn hp).trans
    let g (i : ℕ) := ‖P.F C s (P.err x (i + 1 : ℝ))‖ / (i + 1 : ℝ) - δ / (i + 1 : ℝ)
    have h := harmonic_bound s g hD hδ.le (Ico m n)
      (fun i ht => ((hb _ (hi i ht)).1 s hs).1) (fun i ht => ((hb _ (hi i ht)).1 s hs).2)
    have hcard : H (Ico m n).card ≤ H n := H_mono (by rw [Nat.card_Ico]; omega)
    have hw : ∑ i ∈ Ico m n, δ / (i + 1 : ℝ) = δ * (H n - H m) := by
      rw [← weights hmn, mul_sum]
      simp only [← mul_div_assoc, mul_one]
    unfold g at h
    rw [sum_sub_distrib, hw] at h
    rw [div_le_iff₀ hp]
    linarith only [h, h₁, mul_le_mul_of_nonneg_left hcard hδ.le,
      mul_le_mul_of_nonneg_left hn hδ.le]
  have hsup : sSup ((fun s => ‖P.F C s (S.j (P.mean x m n) - x)‖) '' Set.Ici a) ≤
      10 * δ := by
    apply csSup_le (Set.nonempty_Ici.image _)
    rintro _ ⟨s, hs, rfl⟩
    exact hY s hs
  unfold abelNorm
  linarith only [hX, hsup]

theorem convergence {x : X} (hx : x ∈ P.domain C) :
    Tendsto (fun m => P.abelNorm C (S.j (P.mean x m (upper m)) - x)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [P.estimate C hx (show 0 < ε/12 by positivity)] with m hm
  let z := P.mean x m (upper m)
  have hz := (P.domain C).sub_mem (P.inclusion C (Set.mem_range_self z)) hx
  have h0 : 0 ≤ P.abelNorm C (S.j z - x) :=
    add_nonneg (norm_nonneg _) ((norm_nonneg _).trans
      (le_csSup (P.bounded C hz) ⟨a, Set.self_mem_Ici, rfl⟩))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact (hm _ (upper_spec m).1 (upper_spec m).2).trans_lt (by linarith)

end C0.Ray
end Abel
