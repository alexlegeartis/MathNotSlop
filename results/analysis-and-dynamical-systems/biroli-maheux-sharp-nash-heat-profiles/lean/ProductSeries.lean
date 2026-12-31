import Atomic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open Real Filter Set Finset
open scoped Topology BigOperators
noncomputable section
namespace BM
def prodTime (a r : ℝ) : ℝ := 1/(2*a*r^(a-1))
def prodAlpha (a : ℝ) : ℝ := (a-1)/a
def term (a t : ℝ) (i : ℕ) : ℝ := Real.exp (-2*t*rate a i)
def heatSeries (a t : ℝ) : ℝ := ∑' i, term a t i
def prodLogHeat (a t : ℝ) : ℝ := (1/2:ℝ)*∑' i, Real.log (1+term a t i)
def prodHeat (a t : ℝ) : ℝ := Real.exp (prodLogHeat a t)
theorem prodTime_pos (a r : ℝ) (ha : 1<a) (hr : 0<r) : 0<prodTime a r :=
  div_pos (by norm_num) (mul_pos (by linarith) (Real.rpow_pos_of_pos hr _))

theorem tangent_rpow (a z : ℝ) (ha : 1≤a) (hz : 0≤z) :
    1+a*(z-1)≤z^a := by
  have h := one_add_mul_self_le_rpow_one_add (s := z-1) (by linarith) ha
  have he : 1+(z-1)=z := by ring
  simpa only [he,mul_comm (z-1) a] using h

theorem power_peak (a r z : ℝ) (ha : 1<a) (hr : 0<r) (hz : 0≤z) :
    z-z^a/(a*r^(a-1))≤prodAlpha a*r := by
  have h := tangent_rpow a (z/r) ha.le (by positivity)
  have hpos : 0<a := by linarith
  have hrp := Real.rpow_pos_of_pos hr (a-1)
  have hrp' := Real.rpow_pos_of_pos hr a
  rw [Real.div_rpow hz hr.le] at h
  have h' := (le_div_iff₀ hrp').1 h
  have he : r^a = r^(a-1)*r := by rw [Real.rpow_sub_one hr.ne']; field_simp
  have H : (1+a*(z/r-1))*r^a=a*z*r^(a-1)-(a-1)*(r*r^(a-1)) := by
    rw [he]
    field_simp [hr.ne']
    <;> ring
  rw [H] at h'
  unfold prodAlpha
  apply (mul_le_mul_iff_right₀ (mul_pos hpos hrp)).1
  field_simp [hpos.ne',hrp.ne']
  nlinarith only [h']

theorem prod_scaled_peak (a r ε y : ℝ) (ha : 1<a) (hr : 0<r) (he : 0<ε) (hy : 0≤y) :
    (1+ε)^(a-1)*y-y^a/(a*r^(a-1)) ≤ prodAlpha a*(1+ε)^a*r := by
  let q := (1+ε)^(a-1)
  let R := (1+ε)*r
  have hq : 0<q := Real.rpow_pos_of_pos (by linarith) _
  have hR : 0<R := by dsimp [R]; positivity
  have hp := power_peak a R y ha hR hy
  have h := mul_le_mul_of_nonneg_left hp hq.le
  have hrp : 0<r^(a-1) := Real.rpow_pos_of_pos hr _
  have hpa : 0<a := by linarith
  have hRpow : R^(a-1)=q*r^(a-1) := by unfold R q; rw [Real.mul_rpow (by linarith) hr.le]
  have hqmul : q*(1+ε)=(1+ε)^a := by
    unfold q
    rw [Real.rpow_sub_one (by linarith : 1+ε≠0)]
    field_simp
  rw [hRpow] at h
  have hcan : q*(y-y^a/(a*(q*r^(a-1))))=q*y-y^a/(a*r^(a-1)) := by field_simp [hq.ne',hrp.ne',hpa.ne'] <;> ring
  rw [hcan] at h
  have hright : q*(prodAlpha a*R)=prodAlpha a*(1+ε)^a*r := by
    unfold R
    rw [←hqmul]
    ring
  rwa [hright] at h

theorem term_eq (a r : ℝ) (i : ℕ) :
    term a (prodTime a r) i=Real.exp (-(Real.log (index i+Real.exp 1))^a/(a*r^(a-1))) := by
  unfold term prodTime rate
  congr 1
  ring

theorem term_bound (a r ε : ℝ) (ha : 1<a) (hr : 0<r) (he : 0<ε) (i : ℕ) :
    term a (prodTime a r) i ≤
      Real.exp (prodAlpha a*(1+ε)^a*r)*(index i)^(-(1+ε)^(a-1)) := by
  let y := Real.log (index i+Real.exp 1)
  let q := (1+ε)^(a-1)
  have hq : 0<q := Real.rpow_pos_of_pos (by linarith) _
  have hy : 0<y := log_index_pos i
  have h := prod_scaled_peak a r ε y ha hr he hy.le
  change q*y-y^a/(a*r^(a-1))≤prodAlpha a*(1+ε)^a*r at h
  have hlog : Real.log (index i)≤y := Real.log_le_log (index_pos i) (by linarith [Real.exp_pos 1])
  have hmul := mul_le_mul_of_nonneg_left hlog hq.le
  rw [term_eq,Real.rpow_def_of_pos (index_pos i),←Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -y^a/(a*r^(a-1)) ≤ prodAlpha a*(1+ε)^a*r+Real.log (index i)*(-q)
  rw [neg_div,mul_neg]
  nlinarith only [h,hmul]

theorem pseries_index (q : ℝ) (hq : 1<q) : Summable (fun i : ℕ => (index i)^(-q)) := by
  have h := Real.summable_nat_rpow.mpr (show -q< -1 by linarith)
  have h' := (summable_nat_add_iff (G := ℝ) 1).2 h
  simpa only [Nat.cast_add,Nat.cast_one,index] using h'

theorem prod_series_bound (a r ε : ℝ) (ha : 1<a) (hr : 0<r) (he : 0<ε) :
    Summable (term a (prodTime a r)) ∧
    heatSeries a (prodTime a r)≤
      Real.exp (prodAlpha a*(1+ε)^a*r) * (∑' i, (index i)^(-(1+ε)^(a-1))) := by
  have hq : 1<(1+ε)^(a-1) := Real.one_lt_rpow (by linarith) (by linarith)
  have hp := pseries_index _ hq
  have hsum : Summable (term a (prodTime a r)) :=
    Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (term_bound a r ε ha hr he) (hp.mul_left _)
  refine ⟨hsum,?_⟩
  have h := hsum.tsum_le_tsum (term_bound a r ε ha hr he) (hp.mul_left (Real.exp (prodAlpha a*(1+ε)^a*r)))
  rwa [tsum_mul_left] at h

theorem prod_series_lower (a : ℝ) (ha : 1<a) :
    ∀ᶠ r : ℝ in atTop, Real.exp (prodAlpha a*r)/4≤heatSeries a (prodTime a r) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_atTop.1 Real.tendsto_exp_atTop) (max 4 (2*Real.exp 1))] with r hr hE
  let m := ⌊Real.exp r/2⌋₊
  have hmlo : Real.exp r/4≤(m:ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp r/2)
    have h4 := (le_max_left 4 (2*Real.exp 1)).trans hE
    dsimp [m]
    linarith
  have hmhi : (m:ℝ)≤Real.exp r/2 := Nat.floor_le (by positivity)
  have hpt : ∀ i∈Finset.range m, Real.exp (-r/a)≤term a (prodTime a r) i := by
    intro i hi
    have hii : index i≤(m:ℝ) := by
      unfold index
      have hh := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      exact_mod_cast hh
    have hE2 := (le_max_right 4 (2*Real.exp 1)).trans hE
    have hlog := (Real.log_le_iff_le_exp (show 0< index i+Real.exp 1 by linarith [index_pos i,Real.exp_pos 1])).2
      (show index i+Real.exp 1≤Real.exp r by linarith)
    have hp := Real.rpow_le_rpow (le_of_lt (log_index_pos i)) hlog (show 0≤a by linarith)
    rw [term_eq]
    apply Real.exp_le_exp.mpr
    have hrp := Real.rpow_pos_of_pos hr (a-1)
    have ha0 : 0<a := by linarith
    have heq : r^a=r^(a-1)*r := by rw [Real.rpow_sub_one hr.ne']; field_simp
    rw [heq] at hp
    apply (mul_le_mul_iff_right₀ (mul_pos ha0 hrp)).1
    field_simp [ha0.ne',hrp.ne']
    nlinarith
  have hs := Finset.sum_le_sum hpt
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have hsumm := (prod_series_bound a r 1 ha hr (by norm_num)).1
  have hsum := hsumm.sum_le_tsum (Finset.range m) (fun i _ => Real.exp_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hmlo (Real.exp_nonneg (-r/a))
  have h : Real.exp r/4*Real.exp (-r/a)≤heatSeries a (prodTime a r) := hm.trans (hs.trans hsum)
  have heq : Real.exp r/4*Real.exp (-r/a)=Real.exp (prodAlpha a*r)/4 := by
    rw [div_mul_eq_mul_div,←Real.exp_add]
    unfold prodAlpha
    congr 1
    congr 1
    field_simp
    <;> ring
  rwa [heq] at h
end BM

