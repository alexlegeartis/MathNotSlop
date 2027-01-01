import PowerCalc
import SmallHopital
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

theorem pow2_deriv (t:ℝ) : HasDerivAt (fun x:ℝ=>x^2) (2*t) t := by
  convert (hasDerivAt_id t).pow 2 using 1 <;> try rfl
  change (2:ℝ)*t=2*t^1*1
  ring

theorem pow3_deriv (t:ℝ) : HasDerivAt (fun x:ℝ=>x^3) (3*t^2) t := by
  convert (hasDerivAt_id t).pow 3 using 1 <;> try rfl
  change (3:ℝ)*t^2=3*t^2*1
  ring

theorem near_zero_interval : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ), 0<t ∧ t<1 := by
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (by norm_num : (0:ℝ)<1) : Set.Iio 1 ∈ 𝓝 (0:ℝ)) |> eventually_nhdsWithin_of_eventually_nhds] with t h0 h1
  exact ⟨h0,h1⟩

theorem slope_right {f:ℝ→ℝ} {a:ℝ} (hf:HasDerivAt f a 0) :
    Tendsto (fun t => (f t-f 0)/t) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have H := hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  rw [slope_fun_def_field] at H
  simpa using H

theorem Bt_slope (r:ℝ) : Tendsto (fun t => Bt r t/t) (𝓝[>] (0:ℝ)) (𝓝 (r*(r-1))) := by
  have H := slope_right (Bt_deriv r (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
  norm_num [Bt,diffPow,Btt,sumPow] at H ⊢
  exact H

theorem M_quad_limit {r:ℝ} (hr:r≠0) :
    Tendsto (fun t => (M r t-1)/t^2) (𝓝[>] (0:ℝ)) (𝓝 ((r-1)/2)) := by
  have hB : Tendsto (B r) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have H : Tendsto (B r) (𝓝[>] (0:ℝ)) (𝓝 (B r 0)) := (B_deriv r (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds)
    simpa [B_zero] using H
  have hPow : Tendsto (fun t => (B r t)^(1/r-1)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have H : ContinuousAt (fun x:ℝ => x^(1/r-1)) 1 := (Real.hasDerivAt_rpow_const (p:=1/r-1) (Or.inl one_ne_zero)).continuousAt
    simpa [Function.comp_def] using H.tendsto.comp hB
  have H := ((hPow.const_mul (1/r)).mul (Bt_slope r)).div_const (2:ℝ)
  have he : (1/r*1*(r*(r-1)))/2 = (r-1)/2 := by field_simp
  rw [he] at H
  have hdiv : Tendsto (fun t => ((1/r)*(B r t)^(1/r-1)*Bt r t)/(2*t)) (𝓝[>] (0:ℝ)) (𝓝 ((r-1)/2)) := H.congr' (by
    filter_upwards [near_zero_interval] with t ht
    ring)
  apply Seiffert.lhopital_zero_nhdsGT (f':=fun t => (1/r)*(B r t)^(1/r-1)*Bt r t) (g':=fun t => 2*t)
  · filter_upwards [near_zero_interval] with t ht
    simpa using (M_deriv r hr (by linarith [ht.1]) ht.2).sub_const 1
  · exact Eventually.of_forall pow2_deriv
  · filter_upwards [near_zero_interval] with t ht
    exact mul_ne_zero (by norm_num) ht.1.ne'
  · have H : Tendsto (M r) (𝓝[>] (0:ℝ)) (𝓝 (M r 0)) := (M_cont_t r (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)).tendsto.mono_left nhdsWithin_le_nhds
    rw [M_at_zero] at H
    simpa using H.sub_const 1
  · simpa using (continuous_pow 2).continuousAt (x:=(0:ℝ)) |>.tendsto |>.mono_left nhdsWithin_le_nhds
  · exact hdiv

theorem inverse_cubic_limit {f:ℝ→ℝ} (σ:ℝ) (hf0:f 0=0) (hf:ContinuousAt f 0)
    (hd:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ), HasDerivAt f (1/√(1+σ*t^2)) t) :
    Tendsto (fun t => (f t-t)/t^3) (𝓝[>] (0:ℝ)) (𝓝 (-σ/6)) := by
  let R : ℝ→ℝ := fun t => -σ/(3*√(1+σ*t^2)*(1+√(1+σ*t^2)))
  have hc : ContinuousAt R 0 := by
    unfold R
    have hs : Continuous (fun t:ℝ => √(1+σ*t^2)) := by fun_prop
    exact continuousAt_const.div ((continuousAt_const.mul hs.continuousAt).mul (continuousAt_const.add hs.continuousAt)) (by norm_num)
  have hl : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 (-σ/6)) := by
    have H : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 (R 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    norm_num [R] at H; exact H
  have hpos : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ), 0<1+σ*t^2 := by
    have hc : ContinuousAt (fun t:ℝ => 1+σ*t^2) 0 := by fun_prop
    have he : 0<1+σ*(0:ℝ)^2 := by norm_num
    exact eventually_nhdsWithin_of_eventually_nhds (hc.eventually (lt_mem_nhds he))
  have hdiv : Tendsto (fun t => (1/√(1+σ*t^2)-1)/(3*t^2)) (𝓝[>] (0:ℝ)) (𝓝 (-σ/6)) := hl.congr' (by
    filter_upwards [near_zero_interval,hpos] with t ht hp
    have hs : 0<√(1+σ*t^2) := Real.sqrt_pos.2 hp
    have hh := Real.sq_sqrt hp.le
    dsimp [R]
    field_simp [hs.ne',ht.1.ne',show 1+√(1+σ*t^2)≠0 by positivity]
    nlinarith)
  apply Seiffert.lhopital_zero_nhdsGT (f':=fun t => 1/√(1+σ*t^2)-1) (g':=fun t => 3*t^2)
  · filter_upwards [hd] with t ht
    exact ht.sub (hasDerivAt_id t)
  · exact Eventually.of_forall pow3_deriv
  · filter_upwards [near_zero_interval] with t ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht.1.ne')
  · have H : Tendsto (fun t=>f t-t) (𝓝[>] (0:ℝ)) (𝓝 (f 0-0)) := (hf.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    simpa [hf0] using H
  · simpa using (continuous_pow 3).continuousAt (x:=(0:ℝ)) |>.tendsto |>.mono_left nhdsWithin_le_nhds
  · exact hdiv

theorem arcsin_deriv' {t:ℝ} (hl:-1<t) (hu:t<1) : HasDerivAt Real.arcsin (1/√(1-t^2)) t := by
  simpa [one_div] using Real.hasDerivAt_arcsin (by linarith : t≠-1) (by linarith : t≠1)

theorem P_quad_limit : Tendsto (fun t => (P t-1)/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-1/6)) := by
  have H := inverse_cubic_limit (f:=Real.arcsin) (-1) Real.arcsin_zero Real.continuous_arcsin.continuousAt (by
    filter_upwards [near_zero_interval] with t ht
    simpa [sub_eq_add_neg] using arcsin_deriv' (by linarith [ht.1]) ht.2)
  have Hs := slope_right (arcsin_deriv' (t:=0) (by norm_num) (by norm_num))
  have Hs' : Tendsto (fun t=>Real.arcsin t/t) (𝓝[>] (0:ℝ)) (𝓝 1) := by simpa [Real.arcsin_zero] using Hs
  have Hl := H.neg.div Hs' one_ne_zero
  have Hgoal : Tendsto (fun t => -((Real.arcsin t-t)/t^3)/(Real.arcsin t/t)) (𝓝[>] (0:ℝ)) (𝓝 (-1/6)) := by norm_num at Hl ⊢; exact Hl
  apply Hgoal.congr'
  filter_upwards [near_zero_interval] with t ht
  rw [P_eq ht.1]
  field_simp [ht.1.ne', (Real.arcsin_pos.2 ht.1).ne']
  ring

theorem NS_quad_limit : Tendsto (fun t => (NS t-1)/t^2) (𝓝[>] (0:ℝ)) (𝓝 (1/6)) := by
  have H := inverse_cubic_limit (f:=asinh) 1 asinh_zero (asinh_deriv 0).continuousAt (Eventually.of_forall (fun t => by simpa using asinh_deriv t))
  have Hs := slope_right (asinh_deriv 0)
  have Hs' : Tendsto (fun t=>asinh t/t) (𝓝[>] (0:ℝ)) (𝓝 1) := by simpa [asinh_zero] using Hs
  have Hl := H.neg.div Hs' one_ne_zero
  have Hgoal : Tendsto (fun t => -((asinh t-t)/t^3)/(asinh t/t)) (𝓝[>] (0:ℝ)) (𝓝 (1/6)) := by norm_num at Hl ⊢; exact Hl
  apply Hgoal.congr'
  filter_upwards [near_zero_interval] with t ht
  rw [NS_eq ht.1]
  field_simp [ht.1.ne', (asinh_pos ht.1).ne']
  ring

theorem NS_necessary {r:ℝ} (hr:1<r) (H:∀ t∈Ioo (0:ℝ) 1, NS t < (1+M r t)/2) : 5/3≤r := by
  have hm := (M_quad_limit (by linarith : r≠0)).div_const 2
  have hns := NS_quad_limit
  have Hle : ∀ᶠ t in 𝓝[>] (0:ℝ), (NS t-1)/t^2 ≤ ((M r t-1)/t^2)/2 := by
    filter_upwards [near_zero_interval] with t ht
    have Ht := H t ht
    have hh := div_le_div_of_nonneg_right (show NS t-1≤(M r t-1)/2 by linarith) (sq_nonneg t)
    exact hh.trans_eq (by ring)
  -- Replace the global variant by the eventually-valid limit comparison.
  have hle := le_of_tendsto_of_tendsto hns hm Hle
  linarith

end
end Seiffert
