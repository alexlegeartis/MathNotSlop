import Mean
import Maximal
import LogM
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal
noncomputable section
namespace CFR
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable (X:ℕ→Ω→ℝ) (hm:∀ i,Measurable (X i)) (hi:iIndepFun X μ)
variable (hl:∀ i,μ.map (X i)=gaussianReal 0 1)
def average (k:ℕ) (ω:Ω) : ℝ := T (μ:=μ) X k ω/Real.log (k:ℝ)
include hm hi hl in
lemma ae_endpoints (L:LevyInput Ω) :
    ∀ᵐ ω ∂μ,Tendsto (fun j=>average (μ:=μ) X (Blocks.n (j+1)) ω) atTop (𝓝 0) := by
  filter_upwards [ae_F_zero X hm hi hl,ae_initial X hm hi hl L] with ω hF hinit
  have E : ∀ᶠ j in atTop,F (μ:=μ) X j ω=average (μ:=μ) X (Blocks.n (j+1)) ω := by
    filter_upwards [hinit,Blocks.m_gap] with j hj hgap
    have H := T_add_R (μ:=μ) X (Blocks.n j) (Blocks.m (j+1)) hgap.le ω
    rw [R_eq_zero (μ:=μ) X (ω:=ω) hj,add_zero] at H
    have D := T_add_R (μ:=μ) X (Blocks.m (j+1)) (Blocks.n (j+1)) (Nat.div_le_self _ _) ω
    rw [←H] at D
    unfold F average
    rw [D]
  exact hF.congr' E
lemma idx_tendsto : Tendsto Blocks.idx atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨Blocks.n N+1,?_⟩
  intro k hk
  by_contra! h
  have H := Blocks.n_strict.monotone (show Blocks.idx k+1≤N by omega)
  have := (Blocks.idx_right k).trans H
  omega
lemma log_ratio_inverse : Tendsto (fun j:ℕ=>Real.log (Blocks.n (j+1))/Real.log (Blocks.m (j+1))) atTop (𝓝 1) := by
  have H := Blocks.m_ratio.comp (tendsto_add_atTop_nat 1)
  have J := H.inv₀ (by norm_num : (1:ℝ)≠0)
  simpa only [Function.comp_def,inv_div,inv_one] using J
lemma average_nonneg {k:ℕ} (hk:1 ≤ k) (ω:Ω) : 0≤average (μ:=μ) X k ω :=
  div_nonneg (T_nonneg X _ _) (Real.log_nonneg (by exact_mod_cast hk))
lemma path_limit {ω:Ω}
    (hE:Tendsto (fun j=>average (μ:=μ) X (Blocks.n (j+1)) ω) atTop (𝓝 0))
    (hinit:∀ᶠ j in atTop,∀ k,Blocks.n j < k→k≤Blocks.m (j+1)→S X k ω≤Blocks.a k) :
    Tendsto (fun k=>average (μ:=μ) X k ω) atTop (𝓝 0) := by
  let A:=fun j:ℕ=>average (μ:=μ) X (Blocks.n j) ω
  let B:=fun j:ℕ=>average (μ:=μ) X (Blocks.n (j+1)) ω *
    (Real.log (Blocks.n (j+1))/Real.log (Blocks.m (j+1)))
  have ha : Tendsto A atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp hE
  have hb : Tendsto B atTop (𝓝 0) := by
    simpa [B] using hE.mul log_ratio_inverse
  have hc : Tendsto (fun k=>A (Blocks.idx k)+B (Blocks.idx k)) atTop (𝓝 0) := by
    simpa using (ha.comp idx_tendsto).add (hb.comp idx_tendsto)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact average_nonneg X hk ω
  · have H1 := idx_tendsto.eventually hinit
    have H2 := idx_tendsto.eventually Blocks.m_gap
    have H3 := idx_tendsto.eventually_gt_atTop 0
    filter_upwards [H1,H2,H3,eventually_gt_atTop 1] with k hi hj hg hk
    let j:=Blocks.idx k
    change Blocks.n j<Blocks.m (j+1) at hj
    have hpos : 0 < j := hg
    have hL : Blocks.n j < k := Blocks.idx_left (by omega)
    have hR : k≤Blocks.n (j+1) := Blocks.idx_right k
    have ln : 0<Real.log (Blocks.n j:ℝ) := by
      exact Real.log_pos (by exact_mod_cast (show 1<Blocks.n j from lt_of_lt_of_le (by decide : 1<2) (Blocks.n_ge_two hpos)))
    have lm : 0<Real.log (Blocks.m (j+1):ℝ) := Real.log_pos (by exact_mod_cast (show 1<Blocks.m (j+1) from (lt_of_lt_of_le (by decide : 1<2) (Blocks.n_ge_two hpos)).trans hj))
    have lk : 0<Real.log (k:ℝ) := Real.log_pos (by exact_mod_cast hk)
    have ln' : 0<Real.log (Blocks.n (j+1):ℝ) := logN_pos j
    have Ann : 0≤A j := div_nonneg (T_nonneg X _ _) ln.le
    have Bnn : 0≤B j := mul_nonneg (div_nonneg (T_nonneg X _ _) ln'.le) (div_nonneg ln'.le lm.le)
    change average (μ:=μ) X k ω≤A j+B j
    by_cases hkm:k≤Blocks.m (j+1)
    · have hT := T_add_R (μ:=μ) X (Blocks.n j) k hL.le ω
      rw [R_eq_zero (μ:=μ) X (l:=Blocks.n j) (r:=k) (ω:=ω) (fun l hl hk' => hi l hl (hk'.trans hkm)),add_zero] at hT
      have E : average (μ:=μ) X k ω≤A j := by
        unfold A average
        rw [←hT]
        exact div_le_div_of_nonneg_left (T_nonneg X _ _) ln
          (Real.log_le_log (by exact_mod_cast Blocks.n_pos hpos) (by exact_mod_cast hL.le))
      linarith
    · have hm' : Blocks.m (j+1)<k := Nat.lt_of_not_ge hkm
      have E : average (μ:=μ) X k ω≤B j := by
        unfold B average
        calc T (μ:=μ) X k ω/Real.log (k:ℝ)
          ≤ T (μ:=μ) X (Blocks.n (j+1)) ω/Real.log (k:ℝ) :=
            div_le_div_of_nonneg_right (T_mono X ω hR) lk.le
          _ ≤ T (μ:=μ) X (Blocks.n (j+1)) ω/Real.log (Blocks.m (j+1):ℝ) :=
            div_le_div_of_nonneg_left (T_nonneg X _ _) lm (Real.log_le_log (by exact_mod_cast (show 0<Blocks.m (j+1) by omega)) (by exact_mod_cast hm'.le))
          _ = _ := by field_simp [ln'.ne',lm.ne']
      linarith
include hm hi hl in
lemma ae_average_zero (L:LevyInput Ω) :
    ∀ᵐ ω ∂μ,Tendsto (fun k=>average (μ:=μ) X k ω) atTop (𝓝 0) := by
  filter_upwards [ae_endpoints X hm hi hl L,ae_initial X hm hi hl L] with ω hE hI
  exact path_limit X hE hI
end CFR
