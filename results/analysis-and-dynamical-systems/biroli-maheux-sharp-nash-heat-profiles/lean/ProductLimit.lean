import ProductSeries
import CubeHeat
open Real Filter Set Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
theorem log_one_add_bounds {u : ℝ} (hu : 0≤u) (hu' : u≤1) :
    u/2≤Real.log (1+u) ∧ Real.log (1+u)≤u := by
  have hp : 0<1+u := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hh : u/2≤1-(1+u)⁻¹ := by
    apply (mul_le_mul_iff_right₀ hp).1
    field_simp [hp.ne']
    nlinarith [mul_nonneg hu (show 0≤1-u by linarith)]
  exact ⟨hh.trans hl, by linarith [Real.log_le_sub_one_of_pos hp]⟩

theorem term_range (a t : ℝ) (ht : 0≤t) (i : ℕ) :
    0<term a t i ∧ term a t i≤1 := by
  unfold term
  exact ⟨Real.exp_pos _,by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (le_of_lt (rate_pos a i))])⟩

theorem log_term_summable (a t : ℝ) (ht : 0≤t) (hs : Summable (term a t)) :
    Summable (fun i => Real.log (1+term a t i)) :=
  Summable.of_nonneg_of_le (fun i => Real.log_nonneg (by linarith [(term_range a t ht i).1]))
    (fun i => (log_one_add_bounds (term_range a t ht i).1.le (term_range a t ht i).2).2) hs

theorem prod_log_comparison (a t : ℝ) (ht : 0≤t) (hs : Summable (term a t)) :
    heatSeries a t/4≤prodLogHeat a t ∧ prodLogHeat a t≤heatSeries a t/2 := by
  have hl := log_term_summable a t ht hs
  have hlo := (hs.mul_left (1/2:ℝ)).tsum_le_tsum (fun i => by
      have hh := (log_one_add_bounds (term_range a t ht i).1.le (term_range a t ht i).2).1
      linarith) hl
  have hhi := hl.tsum_le_tsum (fun i => (log_one_add_bounds (term_range a t ht i).1.le (term_range a t ht i).2).2) hs
  rw [tsum_mul_left] at hlo
  unfold heatSeries prodLogHeat
  constructor <;> linarith

theorem cube_log_moment (a t : ℝ) (m : ℕ) :
    Real.log (cubeMoment a t m)=∑ i∈Finset.range m, Real.log (1+term a t i) := by
  unfold cubeMoment
  rw [Real.log_prod (fun i _ => by positivity)]
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.log (1+(refresh a t i)^2))]
  apply Finset.sum_congr rfl
  intro i hi
  unfold refresh term
  congr 2
  rw [pow_two,←Real.exp_add]
  congr 1
  ring

theorem cubeMoment_pos (a t : ℝ) (m : ℕ) : 0<cubeMoment a t m := by
  unfold cubeMoment
  exact Finset.prod_pos (fun _ _ => by positivity)

theorem product_heat_exact (a t : ℝ) (ht : 0≤t) (hs : Summable (term a t)) :
    Real.sqrt (sSup (Set.range (cubeMoment a t)))=prodHeat a t := by
  have hl := log_term_summable a t ht hs
  let L : ℝ := ∑' i, Real.log (1+term a t i)
  have hevery : ∀ m, cubeMoment a t m≤Real.exp L := by
    intro m
    apply (Real.log_le_iff_le_exp (cubeMoment_pos a t m)).1
    rw [cube_log_moment]
    exact hl.sum_le_tsum _ (fun i _ => Real.log_nonneg (by linarith [(term_range a t ht i).1]))
  have hbb : BddAbove (Set.range (cubeMoment a t)) := ⟨_, by rintro _ ⟨m,rfl⟩; exact hevery m⟩
  let M := sSup (Set.range (cubeMoment a t))
  have hpos : 0<M := (cubeMoment_pos a t 0).trans_le (le_csSup hbb ⟨0,rfl⟩)
  have hL : L≤Real.log M := by
    have hc : ∀ m, (∑ i∈Finset.range m, Real.log (1+term a t i))≤Real.log M := fun m => by
      rw [←cube_log_moment]
      exact Real.log_le_log (cubeMoment_pos a t m) (le_csSup hbb ⟨m,rfl⟩)
    exact le_of_tendsto hl.hasSum.tendsto_sum_nat (Eventually.of_forall hc)
  have hmlo : Real.exp L≤M := (Real.le_log_iff_exp_le hpos).1 hL
  have hmhi : M≤Real.exp L := csSup_le (Set.range_nonempty _) (by rintro _ ⟨m,rfl⟩; exact hevery m)
  change Real.sqrt M=_
  rw [le_antisymm hmhi hmlo]
  unfold prodHeat prodLogHeat
  rw [show (1/2:ℝ)*(∑' i, Real.log (1+term a t i))=L/2 by dsimp [L]; ring]
  rw [Real.sqrt_eq_rpow,←Real.exp_mul]
  ring_nf

theorem prod_loglog_limit (a : ℝ) (ha : 1<a) :
    Tendsto (fun r : ℝ => Real.log (Real.log (prodHeat a (prodTime a r)))/r) atTop (𝓝 (prodAlpha a)) := by
  have hα : 0<prodAlpha a := div_pos (by linarith) (by linarith)
  rw [tendsto_order]
  constructor
  · intro l hl
    have hlim : Tendsto (fun r : ℝ => prodAlpha a+Real.log (1/16:ℝ)/r) atTop (𝓝 (prodAlpha a)) := by
      have h := (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).const_mul (Real.log (1/16:ℝ))
      have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => prodAlpha a) atTop (𝓝 (prodAlpha a))).add h
      simpa [div_eq_mul_inv] using h2
    filter_upwards [prod_series_lower a ha,eventually_gt_atTop (0:ℝ),(tendsto_order.mp hlim).1 l hl] with r h hr hlt
    have ht := prodTime_pos a r ha hr
    have hs := (prod_series_bound a r 1 ha hr (by norm_num)).1
    have hc := (prod_log_comparison a _ ht.le hs).1
    have hh : (1/16:ℝ)*Real.exp (prodAlpha a*r)≤prodLogHeat a (prodTime a r) := by linarith
    have hlog := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<1/16) (Real.exp_pos _)) hh
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
    have hdiv := (div_le_div_iff_of_pos_right hr).2 hlog
    have heq : (Real.log (1/16:ℝ)+prodAlpha a*r)/r=prodAlpha a+Real.log (1/16:ℝ)/r := by field_simp [hr.ne']; ring
    rw [heq] at hdiv
    unfold prodHeat
    rw [Real.log_exp]
    exact hlt.trans_le hdiv
  · intro u hu
    -- Pick a fixed dilation factor slightly larger than one, with a continuous
    -- power arbitrarily close to one.
    have hc : ContinuousAt (fun e : ℝ => prodAlpha a*(1+e)^a) 0 :=
      continuousAt_const.mul ((continuous_const.add continuous_id).continuousAt.rpow_const (Or.inr (show 0≤a by linarith)))
    have hfun : (fun e : ℝ => prodAlpha a*(1+e)^a) 0=prodAlpha a := by simp
    have hc' : Tendsto (fun e : ℝ => prodAlpha a*(1+e)^a) (𝓝 0) (𝓝 (prodAlpha a)) := by simpa [ContinuousAt] using hc
    have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, prodAlpha a*(1+e)^a<u :=
      ((tendsto_order.mp hc').2 u hu).filter_mono nhdsWithin_le_nhds
    have hepos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := self_mem_nhdsWithin
    obtain ⟨ε,hε,hεu⟩ := (hepos.and hev).exists
    let C : ℝ := ∑' i, (index i)^(-(1+ε)^(a-1))
    have hq : 1<(1+ε)^(a-1) := Real.one_lt_rpow (by linarith) (by linarith)
    have hpsum := pseries_index _ hq
    have hC : 0<C := by
      have hh := hpsum.sum_le_tsum {0} (fun i _ => Real.rpow_nonneg (index_pos i).le _)
      simp only [Finset.sum_singleton] at hh
      exact (Real.rpow_pos_of_pos (index_pos 0) _).trans_le hh
    have hlim : Tendsto (fun r : ℝ => prodAlpha a*(1+ε)^a+Real.log (C/2)/r) atTop (𝓝 (prodAlpha a*(1+ε)^a)) := by
      have h := (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).const_mul (Real.log (C/2))
      have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => prodAlpha a*(1+ε)^a) atTop (𝓝 (prodAlpha a*(1+ε)^a))).add h
      simpa [div_eq_mul_inv] using h2
    filter_upwards [prod_series_lower a ha,eventually_gt_atTop (0:ℝ),(tendsto_order.mp hlim).2 u hεu] with r hlo hr hlt
    have ht := prodTime_pos a r ha hr
    obtain ⟨hs,hhi⟩ := prod_series_bound a r ε ha hr hε
    have hcomp := prod_log_comparison a _ ht.le hs
    have hl : 0<prodLogHeat a (prodTime a r) := by linarith [Real.exp_pos (prodAlpha a*r),hcomp.1]
    have hh : prodLogHeat a (prodTime a r)≤Real.exp (prodAlpha a*(1+ε)^a*r)*(C/2) := by
      change heatSeries a _≤Real.exp (prodAlpha a*(1+ε)^a*r)*C at hhi
      linarith [hcomp.2]
    have hhlog := Real.log_le_log hl hh
    rw [Real.log_mul (Real.exp_ne_zero _) (by positivity : C/2≠0),Real.log_exp] at hhlog
    have hhdiv := (div_le_div_iff_of_pos_right hr).2 hhlog
    have heq : (prodAlpha a*(1+ε)^a*r+Real.log (C/2))/r=prodAlpha a*(1+ε)^a+Real.log (C/2)/r := by field_simp [hr.ne']
    rw [heq] at hhdiv
    unfold prodHeat
    rw [Real.log_exp]
    exact hhdiv.trans_lt hlt
end BM

