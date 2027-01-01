import Saddle
import LocalLimit
open Filter
open scoped Topology
namespace Lauritzen
lemma head_ratio_aux {q:ℕ→ℝ} {n t:ℕ→ℕ} (k s:ℕ)
    (hq:∀ᶠ i in atTop,0<q i)
    (hn:Tendsto n atTop atTop)
    (ht:Tendsto t atTop atTop)
    (hm:∀ᶠ i in atTop,moment 1 (q i) 0 (n i)=(t i:ℝ)) :
    Tendsto (fun i=>sigma (q i) k (n i)/sigma (q i) 0 (n i)) atTop (𝓝 1) ∧
    Tendsto (fun i=>(((t i-s:ℕ):ℝ)-moment 1 (q i) k (n i))/sigma (q i) k (n i))
      atTop (𝓝 0) := by
  have hm' : Tendsto (fun i=>moment 1 (q i) 0 (n i)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp ht).congr' (hm.mono fun _ H=>H.symm)
  have hσ := (scale_limits 0 hq hn hm').2.1
  have h2 := (head_scale_limit 2 k hq hn hσ).mul (tendsto_inv_atTop_zero.comp hσ)
  have hv : Tendsto (fun i=>1-(moment 2 (q i) 0 k/sigma (q i) 0 (n i)) *
    (sigma (q i) 0 (n i))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h2
  have hr : Tendsto (fun i=>sigma (q i) k (n i)/sigma (q i) 0 (n i)) atTop (𝓝 1) := by
    have H := (Real.continuous_sqrt.continuousAt.tendsto.comp hv)
    simp only [Function.comp_def,Real.sqrt_one] at H
    apply H.congr'
    filter_upwards [hq,hn.eventually (eventually_ge_atTop (k+1))] with i qi ni
    have hpos := sigma_pos qi (by omega : 0<n i)
    have hsum := moment_split 2 (q i) (h:=k) (n:=n i) (by omega)
    rw [←sigma_sq qi.le k (n i),←sigma_sq qi.le 0 (n i)] at hsum
    have he : 1 - moment 2 (q i) 0 k / sigma (q i) 0 (n i) *
        (sigma (q i) 0 (n i))⁻¹ =
        (sigma (q i) k (n i)/sigma (q i) 0 (n i))^2 := by
      field_simp
      nlinarith
    rw [he, Real.sqrt_sq (div_nonneg (show 0≤sigma (q i) k (n i) from Real.sqrt_nonneg _) hpos.le)]
  refine ⟨hr,?_⟩
  have hhead := head_scale_limit 1 k hq hn hσ
  have hz : Tendsto (fun i=>moment 1 (q i) 0 k / sigma (q i) 0 (n i) -
      (s:ℝ)*(sigma (q i) 0 (n i))⁻¹) atTop (𝓝 0) := by
    simpa using hhead.sub ((tendsto_inv_atTop_zero.comp hσ).const_mul (s:ℝ))
  have H := hz.div hr one_ne_zero
  simp only [zero_div] at H
  apply H.congr'
  filter_upwards [hq,hn.eventually (eventually_ge_atTop (k+1)),
    ht.eventually (eventually_ge_atTop s),hm] with i qi ni ti mi
  change ((moment 1 (q i) 0 k / sigma (q i) 0 (n i) - (s:ℝ)*(sigma (q i) 0 (n i))⁻¹)/(sigma (q i) k (n i)/sigma (q i) 0 (n i))) = _
  rw [Nat.cast_sub ti]
  have hsum:=moment_split 1 (q i) (h:=k) (n:=n i) (by omega)
  rw [mi] at hsum
  field_simp [ne_of_gt (sigma_pos qi (by omega : k < n i)),
    ne_of_gt (sigma_pos qi (by omega : 0 < n i))]
  linear_combination hsum
end Lauritzen
