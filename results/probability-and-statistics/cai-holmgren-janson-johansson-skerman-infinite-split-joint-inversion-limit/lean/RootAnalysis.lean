import Root
import TollBound
import Kernel

noncomputable section
open Filter Finset Set Real MeasureTheory Metric
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

def A (m:ℕ) (r:RootSpace) (i:ℕ):ℝ:=weight (J r) m i
def sizes (m:ℕ) (r:RootSpace) (i:ℕ):ℕ:=count (J r) m i
def Bn (ell:ℕ→ℝ) (m:ℕ) (r:RootSpace):E 2:=vec2 (tollY m (U r)) (tollW (J r) m ell)
def B (a:ℝ) (r:RootSpace):E 2:=vec2 (U r-1/2) (1-gamma a*entropy (V r))
lemma meas_sizes (m i:ℕ):Measurable (fun r=>sizes m r i):=measurable_count m i
lemma meas_A (m i:ℕ):Measurable (fun r=>A m r i):=((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp (measurable_count m i)).div_const ((m:ℝ)+1)
lemma A_N_lt (m:ℕ) (r:RootSpace) (i:ℕ):sizes m r i<m+1:=Nat.lt_succ_of_le (count_le ..)
lemma A_nonneg (m:ℕ) (r:RootSpace) (i:ℕ):0≤A m r i:=weight_nonneg ..
lemma A_energy_bound (m:ℕ) (r:RootSpace):coeffEnergy (A m) r≤(fraction m)^2:=by
  have h:∀ i,A m r i≤fraction m:=fun i=>div_le_div_of_nonneg_right (by exact_mod_cast count_le (J r) m i) (by positivity)
  have H (i:ℕ):A m r i^2≤fraction m*A m r i:=by nlinarith [mul_le_mul_of_nonneg_right (h i) (A_nonneg m r i)]
  have hs:=weight_summable (J r) m
  have hd:=Summable.of_nonneg_of_le (fun _=>sq_nonneg _) H (hs.mul_left (fraction m))
  unfold coeffEnergy; refine (hd.tsum_le_tsum H (hs.mul_left _)).trans_eq ?_
  rw [tsum_mul_left]; change fraction m*(∑' i,weight (J r) m i)=_; rw [weight_tsum,pow_two]
lemma A_energy_nonneg (m:ℕ) (r:RootSpace):0≤coeffEnergy (A m) r:=tsum_nonneg (fun _=>sq_nonneg _)
lemma meas_energy {f:RootSpace→ℕ→ℝ} (hf:∀ i,Measurable (fun r=>f r i)):Measurable (coeffEnergy f):=Measurable.tsum (fun i=>(hf i).pow_const 2)
lemma coeff_A {a:ℝ} (R:RootData a) (m:ℕ):CoeffOK R.μ (A m):=by
  refine ⟨meas_A m,Eventually.of_forall (fun r=>(mass_sq_le (fun i=>⟨weight_nonneg ..,weight_le_one ..⟩) (weight_summable (J r) m)).1),?_⟩
  apply (integrable_const (1:ℝ)).mono' (meas_energy (meas_A m)).aestronglyMeasurable
  exact Eventually.of_forall (fun r=>by rw [Real.norm_eq_abs,abs_of_nonneg (A_energy_nonneg m r)]; exact (A_energy_bound m r).trans (by nlinarith [fraction_nonneg m,fraction_le_one m,mul_nonneg (fraction_nonneg m) (sub_nonneg.mpr (fraction_le_one m))]))
lemma coeff_V {a:ℝ} (R:RootData a):CoeffOK R.μ V:=by
  refine ⟨measurable_V,?_,R.square_int⟩
  filter_upwards [R.mass] with r hr; exact (mass_sq_le hr.1 hr.2.1).1
lemma ae_weight_sq_limit {a:ℝ} (R:RootData a):∀ᵐ r ∂R.μ,Tendsto (fun m=>coeffEnergy (fun r i=>A m r i-V r i) r) atTop (𝓝 0):=by
  filter_upwards [R.mass,R.coordinate_lln] with r hr hll
  exact weight_sq_limit hr.1 hr.2.1 hr.2.2.1 hll
lemma ae_A_energy_limit {a:ℝ} (R:RootData a):∀ᵐ r ∂R.μ,Tendsto (fun m=>coeffEnergy (A m) r) atTop (𝓝 (coeffEnergy V r)):=by
  filter_upwards [R.mass,R.coordinate_lln] with r hr hll
  exact weight_mass_sq_limit hr.1 hr.2.1 hr.2.2.1 hll
lemma energy_error_limit {a:ℝ} (R:RootData a):Tendsto (fun m=>∫ r,coeffEnergy (fun r i=>A m r i-V r i) r ∂R.μ) atTop (𝓝 0):=by
  have Hmeas (m:ℕ):Measurable (coeffEnergy (fun r i=>A m r i-V r i)):=meas_energy (fun i=>(meas_A m i).sub (measurable_V i))
  have Hbd:∀ m:ℕ,∀ᵐ r ∂R.μ,‖coeffEnergy (fun r i=>A m r i-V r i) r‖≤(4:ℝ):=by
    intro m; filter_upwards [R.mass] with r hr
    unfold coeffEnergy
    rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg (fun _=>sq_nonneg _))]
    have H (i:ℕ):(A m r i-V r i)^2≤2*(A m r i^2+V r i^2):=by nlinarith [sq_nonneg (A m r i+V r i)]
    have hsa:Summable (fun i=>A m r i^2):=(mass_sq_le (fun i=>⟨weight_nonneg ..,weight_le_one ..⟩) (weight_summable ..)).1
    have hsv:=mass_sq_le hr.1 hr.2.1
    have hsum:=Summable.of_nonneg_of_le (fun i=>sq_nonneg (A m r i-V r i)) H ((hsa.add hsv.1).mul_left 2)
    refine (hsum.tsum_le_tsum H ((hsa.add hsv.1).mul_left 2)).trans ?_
    rw [tsum_mul_left,hsa.tsum_add hsv.1]
    have h1: (∑' i,A m r i^2)≤1:=(A_energy_bound m r).trans (by nlinarith [fraction_nonneg m,fraction_le_one m,mul_nonneg (fraction_nonneg m) (sub_nonneg.mpr (fraction_le_one m))])
    have hvb:=hsv.2; rw [hr.2.2.1] at hvb; linarith
  simpa using tendsto_integral_of_dominated_convergence (fun _ : RootSpace=> (4:ℝ)) (fun m=>(Hmeas m).aestronglyMeasurable) (integrable_const _) Hbd (ae_weight_sq_limit R)
lemma energy_limit {a:ℝ} (R:RootData a):Tendsto (fun m=>∫ r,coeffEnergy (A m) r ∂R.μ) atTop (𝓝 (gamma a/(gamma a+1))):=by
  have H:=tendsto_integral_of_dominated_convergence (fun _ : RootSpace=> (1:ℝ)) (fun m=>(meas_energy (meas_A m)).aestronglyMeasurable) (integrable_const _) (μ:=R.μ) (F:=fun m=>coeffEnergy (A m)) (f:=coeffEnergy V)
    (fun m=>Eventually.of_forall (fun r=>by rw [Real.norm_eq_abs,abs_of_nonneg (A_energy_nonneg m r)]; exact (A_energy_bound m r).trans (by nlinarith [fraction_nonneg m,fraction_le_one m,mul_nonneg (fraction_nonneg m) (sub_nonneg.mpr (fraction_le_one m))]))) (ae_A_energy_limit R)
  exact R.square_mean ▸ H

-- A uniform strict contraction also follows from the mass limits and
-- finite-tree total weight <1. No need for exact multinomial second moment.
lemma uniform_energy {a:ℝ} (ha:admissible a) (R:RootData a):∃ κ:ℝ,0≤κ ∧ κ<1 ∧ ∀ m,(∫ r,coeffEnergy (A m) r ∂R.μ)≤κ^2:=by
  let s:=gamma a/(gamma a+1)
  have hg:=gamma_pos ha
  have hs:0≤s:=by unfold s; positivity
  have hs1:s<1:=(div_lt_one (by positivity)).mpr (by linarith)
  have hlim:=energy_limit R
  obtain ⟨K,hK⟩:=eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (show s<(1+s)/2 by linarith)))
  let b:=max ((fraction K)^2) ((1+s)/2)
  have hb:0≤b:=le_max_of_le_left (sq_nonneg _)
  have hb1:b<1:=max_lt (by nlinarith [fraction_nonneg K,fraction_lt_one K,mul_pos (show 0<1-fraction K by linarith [fraction_lt_one K]) (show 0<1+fraction K by linarith [fraction_nonneg K])]) (by linarith)
  refine ⟨Real.sqrt b,Real.sqrt_nonneg _,(Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact hb1),?_⟩
  intro m; rw [Real.sq_sqrt hb]
  by_cases h:K≤m
  · exact (hK m h).le.trans (le_max_right _ _)
  · have HH:∫ r,coeffEnergy (A m) r ∂R.μ ≤ (fraction m)^2:=by
      exact (integral_mono (coeff_A R m).energy_int (integrable_const _) (A_energy_bound m)).trans_eq (by simp [integral_const])
    have hf:fraction m≤fraction K:=by unfold fraction; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; push_cast; nlinarith [show (m:ℝ)≤K by exact_mod_cast (le_of_not_ge h)]
    exact HH.trans ((pow_le_pow_left₀ (fraction_nonneg m) hf 2).trans (le_max_left _ _))

lemma measurable_tollW (ell:ℕ→ℝ) (m:ℕ):Measurable (fun r:RootSpace=>tollW (J r) m ell):=by
  apply prefix_meas m (fun j=>tollW j m ell); intro j k h; unfold tollW
  rw [occupied_congr h,sum_congr rfl (fun i _=>by rw [count_congr h i])]
lemma measurable_tollY (m:ℕ):Measurable (fun r:RootSpace=>tollY m (U r)):=by
  unfold tollY rank; exact ((((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp (Nat.measurable_floor.comp (measurable_const.mul measurable_U))).sub_const _).div_const _)
lemma measurable_Bn (ell:ℕ→ℝ) (m:ℕ):Measurable (Bn ell m):=continuous_vec2.measurable.comp ((measurable_tollY m).prodMk (measurable_tollW ell m))
lemma measurable_B (a:ℝ):Measurable (B a):=continuous_vec2.measurable.comp ((measurable_U.sub_const _).prodMk (measurable_const.sub (measurable_const.mul measurable_entropy)))

-- Exponential moment bound at the actual root toll. Generic Vitali
-- below upgrades a.s. convergence to the required quadratic norm.
theorem toll_exp_bound {a:ℝ} (ha:admissible a) (R:RootData a) {ell:ℕ→ℝ} {c M:ℝ} (hM:0≤M) (h1:ell 1=0) (hr:∀ n,|residual ell (gamma a) c n|≤M):
    ∃ δ C:ℝ,0<δ ∧ 0≤C ∧ ∀ m,Integrable (fun r=>Real.exp (δ*‖Bn ell m r‖)) R.μ ∧ (∫ r,Real.exp (δ*‖Bn ell m r‖) ∂R.μ)≤C:=by
  let γ:=gamma a
  have hγ:0<γ:=gamma_pos ha
  let D:ℝ:=2+|c|+2*γ+2*M
  let δ:ℝ:=1/2
  let C:=Real.exp (δ*D)* (γ/(γ-δ*γ))
  refine ⟨δ,C,by norm_num,by unfold C; exact mul_nonneg (Real.exp_pos _).le (div_nonneg hγ.le (by unfold δ;linarith)),?_⟩
  intro m
  obtain ⟨he,hmean⟩:=empirical_exp_bound R (t:=δ*γ) (by unfold δ;positivity) (by unfold δ;linarith) m
  have Hdom:∀ᵐ r ∂R.μ,Real.exp (δ*‖Bn ell m r‖)≤Real.exp (δ*D)*Real.exp (δ*γ*empEntropy (J r) m):=by
    filter_upwards [R.mass] with r hr0
    have H:‖Bn ell m r‖≤D+γ*empEntropy (J r) m:=(vec2_norm_le _ _).trans (by unfold D; linarith [tollY_abs ⟨hr0.2.2.2.2.1,hr0.2.2.2.2.2⟩ (m:=m),tollW_bound hγ.le hM hr h1 (J r) m])
    rw [←Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left H (show 0≤δ by norm_num)])
  have hdomInt:Integrable (fun r=>Real.exp (δ*D)*Real.exp (δ*γ*empEntropy (J r) m)) R.μ:=he.const_mul _
  have hi:Integrable (fun r=>Real.exp (δ*‖Bn ell m r‖)) R.μ:=by
    apply hdomInt.mono' (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_Bn ell m).norm)).aestronglyMeasurable
    filter_upwards [Hdom] with r hr; change |Real.exp (δ*‖Bn ell m r‖)|≤_; rw [abs_of_pos (Real.exp_pos _)]; exact hr
  refine ⟨hi,(integral_mono_ae hi hdomInt Hdom).trans ?_⟩
  rw [integral_const_mul]; unfold C; exact mul_le_mul_of_nonneg_left hmean (Real.exp_pos _).le
lemma ae_toll_limit {a:ℝ} (R:RootData a) {ell:ℕ→ℝ} {c M:ℝ} (hM:0≤M) (hr:Tendsto (residual ell (gamma a) c) atTop (𝓝 0)) (hrb:∀ n,|residual ell (gamma a) c n|≤M):
    ∀ᵐ r ∂R.μ,Tendsto (fun m=>Bn ell m r) atTop (𝓝 (B a r)):=by
  filter_upwards [R.mass,R.coordinate_lln,ae_entropy_limit R] with r h hc he
  have H1:=tollY_limit ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩
  have H2:=tollW_limit (fun i=>(h.1 i).1) h.2.1 h.2.2.1 hc he ell (gamma a) c hr M hM hrb
  exact continuous_vec2.continuousAt.tendsto.comp (H1.prodMk_nhds H2)
end SplitLimit
