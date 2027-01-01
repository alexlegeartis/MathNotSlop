import Kernel
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open Set Filter MeasureTheory Metric
namespace Baratchart
noncomputable section

private lemma aa_weights {n : ℕ} (C : Set (E n)) (hc : IsCompact C)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ (s : Finset (E n)) (w : E n → E n → ℝ), (∀ i ∈ s, i ∈ C) ∧
      (∀ i y, 0 ≤ w i y) ∧ (∀ i, ContinuousOn (w i) C) ∧
      (∀ y ∈ C, ∑ i ∈ s, w i y = 1) ∧
      ∀ i y, ¬ dist y i < δ → w i y = 0 := by
  classical
  obtain ⟨t,ht,hf,hcov⟩ := finite_cover_balls_of_compact hc hd
  let s := hf.toFinset
  have hs : ∀ i ∈ s, i ∈ C := fun i hi => ht (hf.mem_toFinset.mp hi)
  let b := fun i y : E n => max (δ - dist y i) 0
  let d := fun y => ∑ i ∈ s, b i y
  have bn (i y) : 0 ≤ b i y := le_max_right _ _
  have bc (i) : Continuous (b i) := by unfold b; fun_prop
  have dc : Continuous d := continuous_finsetSum _ (fun i _ => bc i)
  have dp (y) (hy : y ∈ C) : 0 < d y := by
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hcov hy)
    exact Finset.sum_pos' (fun j _ => bn j y)
      ⟨i,hf.mem_toFinset.mpr hi, lt_max_of_lt_left (sub_pos.mpr (mem_ball.mp hi'))⟩
  let w := fun i y => b i y / d y
  have wn (i y) : 0 ≤ w i y := div_nonneg (bn i y) (Finset.sum_nonneg fun j _ => bn j y)
  have ws (y) (hy : y ∈ C) : ∑ i ∈ s, w i y = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self (dp y hy).ne'

  refine ⟨s,w,hs,wn,fun i => (bc i).continuousOn.div dc.continuousOn
    (fun y hy => (dp y hy).ne'),ws,?_⟩
  intro i y h
  have hb : b i y = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
  simp [w,hb]

private lemma aa_atom {n : ℕ} (μ : Measure (E n)) [IsProbabilityMeasure μ]
    (s : Finset (E n)) (w : E n → E n → ℝ) (hs : ∀ i ∈ s, ‖i‖ < 1)
    (wn : ∀ i y, 0 ≤ w i y) (wi : ∀ i, Integrable (w i) μ)
    (hw : ∀ᵐ y ∂μ, ∑ i ∈ s, w i y = 1) :
    ∃ a : Atom n, ∀ x, potA a x = ∫ y, ∑ i ∈ s, w i y * ker n (x-i) ∂μ := by
  classical
  let v : E n →₀ ℝ := Finsupp.onFinset s (fun i => if i ∈ s then ∫ y, w i y ∂μ else 0)
    (by intro i hi; by_contra h; simp [h] at hi)
  have vs : v.support ⊆ s := by
    intro i hi
    by_contra h
    exact (Finsupp.mem_support_iff.mp hi) (by simp [v,h])
  have ve (i) (hi : i ∈ s) : v i = ∫ y, w i y ∂μ := by simp [v,hi]
  have vt : ∑ i ∈ v.support, v i = 1 := by
    rw [Finset.sum_subset vs (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Finset.sum_congr rfl ve, ← integral_finsetSum _ (fun i _ => wi i)]
    calc
      _ = ∫ _ : E n, (1:ℝ) ∂μ := integral_congr_ae hw
      _ = 1 := by simp
  let a : Atom n := ⟨v, by
    intro i
    by_cases h : i ∈ s
    · rw [ve i h]; exact integral_nonneg (wn i)
    · simp [v,h], vt, fun i hi => hs i (vs hi)⟩

  refine ⟨a,?_⟩
  intro x
  let g : E n → ℝ := fun y => ker n (x-y)
  change potA a x = ∫ y, ∑ i ∈ s, w i y * g i ∂μ
  rw [integral_finsetSum _ (fun i _ => (wi i).mul_const (g i))]
  change ∑ i ∈ v.support, v i * g i = _
  rw [Finset.sum_subset vs (by intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi,zero_mul])]
  exact Finset.sum_congr rfl fun i hi => by rw [ve i hi, integral_mul_const]

private lemma aa_est {n : ℕ} (s : Finset (E n)) (w : E n → E n → ℝ)
    (wn : ∀ i y, 0 ≤ w i y) (g : E n → ℝ) (y : E n) (ε : ℝ)
    (ws : ∑ i ∈ s, w i y = 1)
    (hnear : ∀ i ∈ s, w i y ≠ 0 → dist (g i) (g y) ≤ ε) :
    ‖(∑ i ∈ s, w i y * g i) - g y‖ ≤ ε := by
  have eq' : (∑ i ∈ s, w i y * g i) - g y = ∑ i ∈ s, w i y * (g i - g y) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ws,one_mul]
  rw [eq']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, w i y * ε := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Real.norm_of_nonneg (wn i y)]

      by_cases h : w i y = 0
      · simp [h]
      · rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hnear i hi h) (wn i y)
    _ = ε := by rw [← Finset.sum_mul, ws, one_mul]

lemma atomic_fit {n : ℕ} (μ : Measure (E n)) (C : Set (E n)) (hp : prob μ)
    (hc : compactInside C) (hm : carried μ C) (ε : ℝ) (he : 0 < ε) :
    ∃ a : Atom n, Fits (pot n μ) a ε := by
  classical
  letI : IsProbabilityMeasure μ := ⟨hp⟩
  have ha : ∀ᵐ y ∂μ, y ∈ C := hm
  have intC (f : E n → ℝ) (h : ContinuousOn f C) : Integrable f μ := by
    have H : IntegrableOn f C μ := h.integrableOn_compact hc.1
    unfold IntegrableOn at H
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at H
  let k := fun p : E n × E n => ker n (p.1-p.2)
  have hk : ContinuousOn k (S n 1 ×ˢ C) := by
    intro p h
    have hz : p.1-p.2 ≠ 0 := sub_ne_zero.mpr (fun e =>
      (mem_B.mp (hc.2 h.2)).ne (by rw [← e]; exact mem_S.mp h.1))
    exact (ContinuousAt.comp (f := fun q : E n × E n => q.1-q.2) (ker_contAt hz) (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (((S_compact n 1).prod hc.1).uniformContinuousOn_of_continuous hk) ε he

  obtain ⟨s,w,hs,wn,wc,ws,wz⟩ := aa_weights C hc.1 δ hd
  have wi (i) : Integrable (w i) μ := intC _ (wc i)
  obtain ⟨a,eq⟩ := aa_atom μ s w (fun i hi => mem_B.mp (hc.2 (hs i hi))) wn wi (ha.mono ws)
  refine ⟨a,he.le,?_⟩
  intro x hx
  let g := fun y => ker n (x-y)

  have gi : Integrable g μ := intC g (ContinuousOn.comp (f := fun y : E n => (x,y)) hk
    (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx,hy⟩))
  rw [eq]
  change |(∫ y, ∑ i ∈ s, w i y * g i ∂μ) - ∫ y, g y ∂μ| ≤ ε
  rw [← integral_sub (integrable_finsetSum _ (fun i _ => (wi i).mul_const (g i))) gi,
      ← Real.norm_eq_abs]
  suffices H : ∀ᵐ y ∂μ, ‖(∑ i ∈ s, w i y * g i) - g y‖ ≤ ε by
    simpa using norm_integral_le_of_norm_le_const H
  filter_upwards [ha] with y hy

  apply aa_est s w wn g y ε (ws y hy)
  intro i hi h
  have hdi : dist y i < δ := Classical.byContradiction fun hn => h (wz i y hn)
  exact (hu (x,i) ⟨hx,hs i hi⟩ (x,y) ⟨hx,hy⟩
    (by rw [Prod.dist_eq]; exact max_lt (by change dist x x < δ; rwa [dist_self]) (by change dist i y < δ; rwa [dist_comm]))).le
end
end Baratchart
