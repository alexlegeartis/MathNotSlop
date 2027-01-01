import Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Exp
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace Baratchart
noncomputable section

lemma scalar_anti (n : ℕ) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    scalar n b≤scalar n a := by
  by_cases hn : n=2
  · simp only [scalar,hn,if_true]
    exact neg_le_neg (Real.log_le_log ha hab)
  · simp only [scalar,hn,if_false]
    exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hab _)
lemma scalar_contAt (n : ℕ) {a : ℝ} (ha : 0<a) : ContinuousAt (scalar n) a := by
  by_cases hn : n=2
  · have he : scalar n=(fun t : ℝ=>-Real.log t) := by funext t; simp [scalar,hn]
    rw [he]
    exact (Real.continuousAt_log ha.ne').neg
  · have he : scalar n=(fun t : ℝ=>(t^(n-2))⁻¹) := by funext t; simp [scalar,hn]
    rw [he]
    exact (continuousAt_id.pow (n-2)).inv₀ (pow_ne_zero _ ha.ne')
lemma ker_contAt {n : ℕ} {z : E n} (hz : z≠0) : ContinuousAt (ker n) z :=
  (scalar_contAt n (norm_pos_iff.mpr hz)).comp continuous_norm.continuousAt
lemma ker_ctOn {n : ℕ} {y : E n} (hy : ‖y‖<1) :
    ContinuousOn (fun x : E n=>ker n (x-y)) (S n 1) := by
  intro x hx
  have he : x-y≠0 := by
    intro h; have hxy := sub_eq_zero.mp h
    rw [hxy] at hx
    linarith [mem_S.mp hx]
  have hc : ContinuousAt (fun z : E n=>z-y) x := continuousAt_id.sub continuousAt_const
  have H : ContinuousAt (fun z : E n=>ker n (z-y)) x := ContinuousAt.comp (f:=fun z : E n=>z-y) (ker_contAt he) hc
  exact H.continuousWithinAt
lemma scalar_lower (n : ℕ) {a : ℝ} (ha : 0<a) (h2 : a≤2) : -Real.log 2≤scalar n a := by
  by_cases hn : n=2
  · simpa only [scalar,hn,if_true] using neg_le_neg (Real.log_le_log ha h2)
  · simp only [scalar,hn,if_false]
    exact (neg_nonpos.mpr (Real.log_nonneg (by norm_num))).trans (inv_nonneg.mpr (pow_nonneg ha.le _))
lemma ker_lower {n : ℕ} {x y : E n} (hx : x∈S n 1) (hy : ‖y‖<1) :
    -Real.log 2≤ker n (x-y) := by
  have hx' := mem_S.mp hx
  have hp : 0<‖x-y‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [sub_eq_zero.mp he] at hx'
    linarith
  exact scalar_lower n hp (by linarith [norm_sub_le x y])
lemma scalar_blowup {n : ℕ} (hn : 2≤n) (M : ℝ) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ, 0<t → t<δ → M<scalar n t := by
  by_cases h2 : n=2
  · refine ⟨Real.exp (-M),Real.exp_pos _,?_⟩
    intro t ht htd
    rw [scalar,if_pos h2]
    have H := Real.log_lt_log ht htd
    rw [Real.log_exp] at H
    linarith
  · let Q := max 1 (M+1)
    have hQ : 0<Q := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨Q⁻¹,inv_pos.mpr hQ,?_⟩
    intro t ht htd
    have h1 : t<1 := htd.trans_le (inv_le_one_of_one_le₀ (le_max_left _ _))
    have hpow : t^(n-2)≤t := by
      simpa using (pow_le_pow_of_le_one ht.le h1.le (show 1≤n-2 by omega) : t^(n-2)≤t^1)
    rw [scalar,if_neg h2]
    calc
      M < Q := by have H := le_max_right (1:ℝ) (M+1); linarith
      _ < t⁻¹ := by
        have h := (inv_lt_inv₀ (inv_pos.mpr hQ) ht).2 htd
        simpa using h
      _ ≤ (t^(n-2))⁻¹ := inv_anti₀ (pow_pos ht _) hpow

lemma ker_measurable (n : ℕ) : Measurable (ker n) := by
  unfold ker scalar
  split_ifs
  · fun_prop
  · fun_prop
lemma scalar_measurable (n : ℕ) : Measurable (scalar n) := by
  unfold scalar
  split_ifs <;> fun_prop
lemma q_cont (n : ℕ) : Continuous (fun p:E n×E n=>q n p.1 p.2) := by
  unfold q
  fun_prop
lemma G_measurable (n : ℕ) : Measurable (fun p:E n×E n=>G n p.1 p.2) := by
  unfold G H
  apply Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
  · exact measurable_const
  · apply Measurable.ennreal_ofReal
    exact (ker_measurable n |>.comp (measurable_fst.sub measurable_snd)).sub
      ((scalar_measurable n).comp (q_cont n).measurable)

/-- Uniform radius bounds for the Kelvin correction. -/
lemma q_bounds {n : ℕ} {x y:E n} (hx : ‖x‖≤1) (hy : ‖y‖<1) :
    1-‖y‖≤q n x y ∧ q n x y≤1+‖y‖ := by
  have hab := abs_le.mp (abs_real_inner_le_norm x y)
  have hn := mul_le_mul_of_nonneg_right hx (norm_nonneg y)
  have hxy : 0≤‖x‖*‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  have hd : (1-‖x‖*‖y‖)^2≤1 - 2*inner ℝ x y + ‖x‖^2*‖y‖^2 := by nlinarith [hab.2]
  have hu : 1 - 2*inner ℝ x y + ‖x‖^2*‖y‖^2≤(1+‖x‖*‖y‖)^2 := by nlinarith [hab.1]
  have hl := Real.le_sqrt_of_sq_le hd
  have hr := Real.sqrt_le_iff.mpr ⟨by linarith,hu⟩
  exact ⟨(by linarith : 1-‖y‖≤1-‖x‖*‖y‖).trans hl,hr.trans (by linarith)⟩
lemma H_bounds_A {n : ℕ} (hn : 2≤n) {x y:E n} (hx : x∈B n) (hy : y∈A n) :
    (if n=2 then -Real.log 2 else 0)≤H n x y ∧
    H n x y≤(if n=2 then Real.log 5 else (5:ℝ)^(n-2)) := by
  have h := q_bounds (mem_B.mp hx).le (by linarith [(A_norm hn hy).2])
  have ha : (1:ℝ)/5≤q n x y := by linarith [(A_norm hn hy).2,h.1]
  have hb : q n x y≤2 := by linarith [(A_norm hn hy).2,h.2]
  have hp : 0<q n x y := by linarith
  have hl := scalar_anti n hp hb
  have hu := scalar_anti n (by norm_num : (0:ℝ)<1/5) ha
  by_cases h2 : n=2
  · simp only [H,scalar,h2,if_true] at hl hu ⊢
    rw [one_div,Real.log_inv] at hu
    exact ⟨hl,by linarith⟩
  · simp only [H,scalar,h2,if_false] at hl hu ⊢
    refine ⟨inv_nonneg.mpr (pow_nonneg hp.le _),?_⟩
    rw [one_div,inv_pow,inv_inv] at hu
    exact hu

/-- The nonnegative extended-real representation does not clip the true
Green kernel at distinct points of the open unit ball. -/
lemma G_no_clipping {n : ℕ} {x y : E n} (hx : x∈B n) (hy : y∈B n) (hne : x≠y) :
    (G n x y).toReal=ker n (x-y)-H n x y := by
  have hp : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hx2 : 0≤1-‖x‖^2 := by
    have hh := mem_B.mp hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) (norm_nonneg x)]
  have hy2 : 0≤1-‖y‖^2 := by
    have hh := mem_B.mp hy
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) (norm_nonneg y)]
  have hz : ‖x-y‖^2≤1-2*inner ℝ x y+‖x‖^2*‖y‖^2 := by
    rw [norm_sub_sq_real]
    nlinarith [mul_nonneg hx2 hy2]
  have hq : ‖x-y‖≤q n x y := Real.le_sqrt_of_sq_le hz
  have hf : 0≤ker n (x-y)-H n x y := sub_nonneg.mpr (scalar_anti n hp hq)
  rw [G,if_neg hne,ENNReal.toReal_ofReal hf]

end
end Baratchart
