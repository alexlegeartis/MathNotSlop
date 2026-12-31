import Monotonicity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ST
open Set Filter
open scoped Topology BigOperators
noncomputable section

/-- Adjacent cells with exact midpoint n² and length 2n. This makes the
large-radius limit a telescoping mean-value estimate instead of invoking
an unformalized improper Riemann sum. -/
def C (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)+1)
theorem C_nonneg (n : ℕ) : 0≤C n := by unfold C; positivity
theorem C_lo (n : ℕ) : C n = (N n)^2-N n := by unfold C N; ring
theorem C_hi (n : ℕ) : C (n+1) = (N n)^2+N n := by unfold C N; push_cast; ring
theorem C_lt (n : ℕ) : C n<C (n+1) := by rw [C_lo,C_hi]; linarith [N_pos n]

def cell (μ r : ℝ) (n : ℕ) : ℝ :=
  (r^2+C n)^(-μ)-(r^2+C (n+1))^(-μ)

theorem shifted_hasDeriv {μ r u : ℝ} (hr : 0<r) (hu : 0≤u) :
    HasDerivAt (fun v : ℝ => (r^2+v)^(-μ)) (-μ*(r^2+u)^(-(1+μ))) u := by
  have hh : 0<r^2+u := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) hu
  have h := ((hasDerivAt_const u (r^2)).add (hasDerivAt_id u)).rpow_const (p:=-μ) (Or.inl hh.ne')
  simpa only [Pi.add_apply,id_eq,zero_add,one_mul,show -μ-1=-(1+μ) by ring] using h

theorem cell_mvt {μ r : ℝ} (hμ : 0<μ) (hr : 0<r) (n : ℕ) :
    ∃ c ∈ Ioo (C n) (C (n+1)), cell μ r n=μ*(2*N n)*(r^2+c)^(-(1+μ)) := by
  have hcont : ContinuousOn (fun u : ℝ => (r^2+u)^(-μ)) (Icc (C n) (C (n+1))) :=
    (continuousOn_const.add continuousOn_id).rpow_const (fun u hu => Or.inl
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) ((C_nonneg n).trans hu.1)).ne')
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => (r^2+u)^(-μ))
    (fun u => -μ*(r^2+u)^(-(1+μ))) (C_lt n) hcont
    (fun u hu=> shifted_hasDeriv hr ((C_nonneg n).trans hu.1.le))
  rw [eq_div_iff (sub_ne_zero.mpr (C_lt n).ne')] at he
  refine ⟨c,hc,?_⟩
  unfold cell
  have hdiff : C (n+1)-C n=2*N n := by rw [C_hi,C_lo]; ring
  rw [hdiff] at he
  linarith

theorem cell_nonneg {μ r : ℝ} (hμ : 0<μ) (hr : 0<r) (n : ℕ) :
    0≤cell μ r n := by
  obtain ⟨c,hc,he⟩ := cell_mvt hμ hr n
  rw [he]
  exact mul_nonneg (by positivity [N_pos n]) (Real.rpow_nonneg (by nlinarith [C_nonneg n,hc.1]) _)

theorem cell_finite_sum (μ r : ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range m, cell μ r n = (r^2)^(-μ)-(r^2+C m)^(-μ) := by
  induction m with
  | zero => simp [C]
  | succ m ih => rw [Finset.sum_range_succ,ih]; unfold cell; ring

theorem C_atTop : Tendsto C atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  refine ⟨k,?_⟩
  intro n hn
  have hh : (k:ℝ)≤n := by exact_mod_cast hn
  unfold C
  nlinarith [sq_nonneg (n:ℝ)]

theorem cell_hasSum {μ r : ℝ} (hμ : 0<μ) (hr : 0<r) :
    HasSum (cell μ r) ((r^2)^(-μ)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (cell_nonneg hμ hr) _).2
  have hc : Tendsto (fun n => r^2+C n) atTop atTop := tendsto_atTop_add_const_left _ _ C_atTop
  have ht := (tendsto_rpow_neg_atTop hμ).comp hc
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (r^2)^(-μ)) atTop (𝓝 ((r^2)^(-μ)))).sub ht
  simpa only [Function.comp_def,sub_zero,← cell_finite_sum] using h

/-- All midpoint errors are relative O(1/r), uniformly over n. -/
theorem cell_squeeze {μ r : ℝ} (hμ : 0<μ) (hr : 1<r) (n : ℕ) :
    (1+1/r)^(-(1+μ))*μ*term (1+μ) (r^2) n ≤ cell μ r n ∧
    cell μ r n ≤ (1-1/r)^(-(1+μ))*μ*term (1+μ) (r^2) n := by
  have hr' : 0<r := by linarith
  obtain ⟨c,hc,he⟩ := cell_mvt hμ hr' n
  let b := r^2+(N n)^2
  have hb : 0<b := by dsimp [b]; positivity
  have hn : N n≤b/r := by
    apply (le_div_iff₀ hr').2
    dsimp [b]
    nlinarith [sq_nonneg (r-N n)]
  have hs : (1-1/r)>0 := by
    have h : (1:ℝ)/r<1 := (div_lt_iff₀ hr').2 (by simpa using hr)
    linarith
  have hl : (1-1/r)*b ≤ r^2+c := by
    have hc' := hc.1
    rw [C_lo] at hc'
    dsimp [b] at *
    calc
      _ = r^2+N n^2-(r^2+N n^2)/r := by ring
      _ ≤ _ := by linarith
  have hu : r^2+c ≤ (1+1/r)*b := by
    have hc' := hc.2
    rw [C_hi] at hc'
    dsimp [b] at *
    calc
      _ ≤ r^2+N n^2+(r^2+N n^2)/r := by linarith
      _ = _ := by ring
  have hcpos : 0<r^2+c := by nlinarith [C_nonneg n,hc.1]
  have hL := Real.rpow_le_rpow_of_nonpos hcpos hu (show -(1+μ)≤0 by linarith)
  have hU := Real.rpow_le_rpow_of_nonpos (mul_pos hs hb) hl (show -(1+μ)≤0 by linarith)
  rw [Real.mul_rpow (by positivity : 0≤1+1/r) hb.le] at hL
  rw [Real.mul_rpow hs.le hb.le] at hU
  have hmul := mul_nonneg hμ.le (show 0≤2*N n by positivity [N_pos n])
  have lower := mul_le_mul_of_nonneg_left hL hmul
  have upper := mul_le_mul_of_nonneg_left hU hmul
  rw [he]
  unfold term
  change _ ≤ _ ∧ _ ≤ _
  dsimp [b] at lower upper
  constructor
  · rw [add_comm (r^2) (N n^2)] at lower
    simpa only [mul_assoc,mul_left_comm,mul_comm] using lower
  · rw [add_comm (r^2) (N n^2)] at upper
    simpa only [mul_assoc,mul_left_comm,mul_comm] using upper

theorem M_scaled_bounds {μ r : ℝ} (hμ : 0<μ) (hr : 1<r) :
    (1-1/r)^(1+μ)/μ ≤ (r^2)^μ*M (1+μ) (r^2) ∧
    (r^2)^μ*M (1+μ) (r^2) ≤ (1+1/r)^(1+μ)/μ := by
  have hr' : 0<r := by linarith
  have hp : 0<1+1/r := by positivity
  have hδ : (1:ℝ)/r<1 := (div_lt_iff₀ hr').2 (by simpa using hr)
  have hm : 0<1-1/r := by linarith
  have hf := term_summable (ν:=1+μ) (by linarith) (sq_nonneg r)
  have hc := cell_hasSum hμ hr'
  have hl := Summable.tsum_le_tsum (fun n => (cell_squeeze hμ hr n).1) (hf.mul_left _) hc.summable
  have hu := Summable.tsum_le_tsum (fun n => (cell_squeeze hμ hr n).2) hc.summable (hf.mul_left _)
  rw [tsum_mul_left,hc.tsum_eq] at hl hu
  change (1+1/r)^(-(1+μ))*μ*M (1+μ) (r^2) ≤ (r^2)^(-μ) at hl
  change (r^2)^(-μ) ≤ (1-1/r)^(-(1+μ))*μ*M (1+μ) (r^2) at hu
  rw [Real.rpow_neg hp.le,Real.rpow_neg (sq_nonneg r)] at hl
  rw [Real.rpow_neg hm.le,Real.rpow_neg (sq_nonneg r)] at hu
  have hR : 0<(r^2)^μ := Real.rpow_pos_of_pos (sq_pos_of_pos hr') _
  have hL : 0<(1-1/r)^(1+μ) := Real.rpow_pos_of_pos hm _
  have hU : 0<(1+1/r)^(1+μ) := Real.rpow_pos_of_pos hp _
  constructor
  · apply (div_le_iff₀ hμ).2
    have hh := mul_le_mul_of_nonneg_left hu (mul_pos hR hL).le
    have e1 : ((r^2)^μ * (1-1/r)^(1+μ))*((r^2)^μ)⁻¹ = (1-1/r)^(1+μ) := by
      rw [mul_comm ((r^2)^μ)]
      exact mul_inv_cancel_right₀ hR.ne' _
    have e2 : ((r^2)^μ * (1-1/r)^(1+μ))*(((1-1/r)^(1+μ))⁻¹*μ*M (1+μ) (r^2)) =
        (r^2)^μ*M (1+μ) (r^2)*μ := by
      let L := (1-1/r)^(1+μ)
      have hLn : L ≠ 0 := hL.ne'
      change ((r^2)^μ*L)*(L⁻¹*μ*M (1+μ) (r^2))=_
      calc
        _ = (r^2)^μ*(L*L⁻¹)*M (1+μ) (r^2)*μ := by ring
        _ = _ := by rw [mul_inv_cancel₀ hLn,mul_one]
    rw [e1,e2] at hh
    exact hh
  · apply (le_div_iff₀ hμ).2
    have hh := mul_le_mul_of_nonneg_left hl (mul_pos hR hU).le
    have e1 : ((r^2)^μ * (1+1/r)^(1+μ))*((r^2)^μ)⁻¹ = (1+1/r)^(1+μ) := by
      rw [mul_comm ((r^2)^μ)]
      exact mul_inv_cancel_right₀ hR.ne' _
    have e2 : ((r^2)^μ * (1+1/r)^(1+μ))*(((1+1/r)^(1+μ))⁻¹*μ*M (1+μ) (r^2)) =
        (r^2)^μ*M (1+μ) (r^2)*μ := by
      let L := (1+1/r)^(1+μ)
      have hLn : L ≠ 0 := hU.ne'
      change ((r^2)^μ*L)*(L⁻¹*μ*M (1+μ) (r^2))=_
      calc
        _ = (r^2)^μ*(L*L⁻¹)*M (1+μ) (r^2)*μ := by ring
        _ = _ := by rw [mul_inv_cancel₀ hLn,mul_one]
    rw [e1,e2] at hh
    exact hh

theorem M_large_limit {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun r : ℝ => (r^2)^μ*S (1+μ) r) atTop (𝓝 (1/μ)) := by
  have hδ : Tendsto (fun r : ℝ => (1:ℝ)/r) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hpos' := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).add hδ
  have hneg' := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).sub hδ
  have hpos : Tendsto (fun r : ℝ => 1+1/r) atTop (𝓝 1) := by simpa using hpos'
  have hneg : Tendsto (fun r : ℝ => 1-1/r) atTop (𝓝 1) := by simpa using hneg'
  have hp := ((Real.continuousAt_rpow_const 1 (1+μ) (Or.inl one_ne_zero)).tendsto.comp hpos).div_const μ
  have hm := ((Real.continuousAt_rpow_const 1 (1+μ) (Or.inl one_ne_zero)).tendsto.comp hneg).div_const μ
  simp only [Function.comp_def,Real.one_rpow] at hp hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hp
    ((eventually_gt_atTop 1).mono (fun r hr => (M_scaled_bounds hμ hr).1))
    ((eventually_gt_atTop 1).mono (fun r hr => (M_scaled_bounds hμ hr).2))

end
end ST
