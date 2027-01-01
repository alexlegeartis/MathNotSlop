import Phase
open Set Filter Topology Finset
namespace GammaRatio
noncomputable section

lemma angle_to_zero {x t:ℝ} (h:0<x+t) :
    Tendsto (fun y:ℝ=>angle x y t) (𝓝[>]0) (𝓝 0) := by
  have hdiv : Tendsto (fun y:ℝ=>(x+t)/y) (𝓝[>]0) atTop := by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop h)
  have har := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  have hh := tendsto_const_nhds (x:=Real.pi/2) |>.sub har
  simpa [angle,Function.comp_def] using hh
lemma angle_to_pi {x t:ℝ} (h:x+t<0) :
    Tendsto (fun y:ℝ=>angle x y t) (𝓝[>]0) (𝓝 Real.pi) := by
  have hdiv : Tendsto (fun y:ℝ=>(x+t)/y) (𝓝[>]0) atBot := by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg h)
  have har := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv
  have hh := tendsto_const_nhds (x:=Real.pi/2) |>.sub har
  convert hh using 1
  · rfl
  · congr 1; ring

lemma phaseSum_crossing_limit {h : ℝ} (hh : 0<h) : ∃ x : ℝ,
    Tendsto (fun y : ℝ=>phaseSum h x y ⌈h⌉₊) (𝓝[>]0) (𝓝 ((⌈h⌉₊:ℝ)*Real.pi)) := by
  obtain ⟨x,hx⟩ := crossing hh
  refine ⟨x,?_⟩
  unfold phaseSum
  have h := tendsto_finset_sum (range ⌈h⌉₊) (fun k hk =>
    (angle_to_pi ((hx k).2.1 (mem_range.mp hk))).sub
      (angle_to_zero (show 0<x+((k:ℝ)+h) by linarith [(hx k).1])))
  simpa using h

lemma phase_near_ceiling (p : LogGammaPrior) {h a : ℝ} (hh : 0<h) (ha : 0<a)
    (ham : 1<a*(⌈h⌉₊:ℝ)) : ∃ z:ℂ, 0<z.im ∧ Real.pi<a*phase p h z := by
  obtain ⟨x,hx⟩ := phaseSum_crossing_limit hh
  have hlt : Real.pi < a*((⌈h⌉₊:ℝ)*Real.pi) := by nlinarith [Real.pi_pos]
  have hlim : Tendsto (fun y : ℝ => a*phaseSum h x y ⌈h⌉₊) (𝓝[>]0) (𝓝 (a*((⌈h⌉₊:ℝ)*Real.pi))) :=
    tendsto_const_nhds.mul hx
  have ev : ∀ᶠ y : ℝ in 𝓝[>]0, Real.pi<a*phaseSum h x y ⌈h⌉₊ :=
    hlim.eventually (Ioi_mem_nhds hlt)
  have hpos : ∀ᶠ y : ℝ in 𝓝[>]0, 0<y := self_mem_nhdsWithin
  obtain ⟨y,hy,hy'⟩ := (hpos.and ev).exists
  let z : ℂ := ⟨x,y⟩
  have hz : 0<z.im := hy
  have hs := phase_lower_sum p hh hz ⌈h⌉₊
  exact ⟨z,hz,hy'.trans_le (mul_le_mul_of_nonneg_left hs ha.le)⟩

end
end GammaRatio
