import Abel

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

def Plateau (C : Clock) (a : ℕ→ℝ) (d : ℝ) : Prop :=
  ∀ l>0, ∀ u>l, ∀ e>0, ∀ M>0, ∃ y>M, ∀ n : ℕ,
    l*y≤C.H n → C.H n≤u*y → |ordinary C a n-d|≤e

theorem upper_ordinary (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) :
    Upper atTop (ordinary C a) (limsup (ordinary C a) atTop) :=
  (upper_iff (Eventually.of_forall (ordinary_bounds C a ha))).mpr le_rfl

theorem lower_ordinary (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) :
    Lower atTop (ordinary C a) (liminf (ordinary C a) atTop) :=
  (lower_iff (Eventually.of_forall (ordinary_bounds C a ha))).mpr le_rfl

theorem ordinary_lim_bounds (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) :
    0≤liminf (ordinary C a) atTop ∧
    liminf (ordinary C a) atTop≤limsup (ordinary C a) atTop ∧
    limsup (ordinary C a) atTop≤1 := by
  have hb : ∀ᶠ n in atTop, 0≤ordinary C a n ∧ ordinary C a n≤1 :=
    Eventually.of_forall (ordinary_bounds C a ha)
  refine ⟨(lower_iff hb).mp (fun e he => Eventually.of_forall fun n => by linarith [(ordinary_bounds C a ha n).1]),
    liminf_le_limsup ⟨1,hb.mono fun _ h => h.2⟩ ⟨0,hb.mono fun _ h => h.1⟩,
    (upper_iff hb).mp (fun e he => Eventually.of_forall fun n => by linarith [(ordinary_bounds C a ha n).2])⟩

theorem gamma_head_bound (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a)
    (t : ℝ) (ht : 0<t) (N : ℕ) :
    (∑ n∈range N,gammaWeight C t n*ordinary C a n) ≤ t*(∑ n∈range N,C.H n) := by
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  calc
    _ ≤ gammaWeight C t n := mul_le_of_le_one_right (gamma_nonneg C t ht.le n) (ordinary_bounds C a ha n).2
    _ ≤ t*C.H n := by
      unfold gammaWeight
      apply mul_le_of_le_one_right (mul_nonneg ht.le (C.nonneg n))
      unfold mass
      linarith [survival_le_one C t ht.le n,survival_pos C t (n+1)]

theorem ordinary_upper_to_analytic (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (ha : UnitSeq a)
    {d : ℝ} (hd : 0≤d) (hu : Upper atTop (ordinary C a) d) :
    Upper posZero (Delta C a) d := by
  intro e he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu (e/2) (by positivity))
  have hl := constant_mul_zero (∑ n∈range N,C.H n)
  have hsmall : ∀ᶠ t in posZero, t*(∑ n∈range N,C.H n)<e/2 := by
    simpa [mul_comm] using hl.eventually (Iio_mem_nhds (show (0:ℝ)<e/2 by positivity))
  filter_upwards [pos_eventually,hsmall] with t ht ht'
  have hb := gamma_hasSum C h0 t ht
  have ha' := abel_hasSum C h0 a ha t ht
  have hh := sum_compare_tail ha'.summable hb.summable
    (fun n => gamma_nonneg C t ht.le n) (show 0≤d+e/2 by positivity)
    (gamma_head_bound C a ha t ht N) (fun n hn => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hN n hn) (gamma_nonneg C t ht.le n))
  rw [ha'.tsum_eq,hb.tsum_eq] at hh
  nlinarith [mul_le_of_le_one_right (show 0≤d+e/2 by positivity) (Delta_bounds C oneSeq oneUnit t ht).2]

theorem ordinary_analytic_upper_le (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (ha : UnitSeq a) :
    limsup (Delta C a) posZero≤limsup (ordinary C a) atTop := by
  have hb := ordinary_lim_bounds C a ha
  exact (upper_iff (pos_eventually.mono fun t ht => Delta_bounds C a ha t ht)).mp
    (ordinary_upper_to_analytic C h0 a ha (hb.1.trans hb.2.1) (upper_ordinary C a ha))

/-- Uniform compact-window contribution estimate. -/
theorem weighted_window_bound (C : Clock) (h0 : C.H 0=0)
    (a : ℕ→ℝ) (ha : UnitSeq a) (d l u e t : ℝ)
    (hd : d∈Icc (0:ℝ) 1) (hl : 0≤l) (he : 0≤e) (ht : 0<t)
    (hmid : ∀ n, l≤t*C.H n → t*C.H n≤u → |ordinary C a n-d|≤e) :
    |Delta C a t-d*Delta C oneSeq t|≤e*Delta C oneSeq t+l+8*exp (-u/4) := by
  let k := 8*exp (-u/4)
  have hk : 0≤k := by positivity
  let M := fun n => e*gammaWeight C t n+l*mass C t n+k*mass C (t/4) n
  have hM : HasSum M (e*Delta C oneSeq t+l*survival C t 0+k*survival C (t/4) 0) :=
    (((gamma_hasSum C h0 t ht).mul_left e).add ((mass_hasSum C t ht).mul_left l)).add
      ((mass_hasSum C (t/4) (by positivity)).mul_left k)
  have hM0 : ∀ n, 0≤M n := fun n => by
    exact add_nonneg (add_nonneg (mul_nonneg he (gamma_nonneg C t ht.le n))
      (mul_nonneg hl (mass_nonneg C t ht.le n)))
      (mul_nonneg hk (mass_nonneg C _ (by positivity) n))
  have hpoint : ∀ n, gammaWeight C t n*|ordinary C a n-d|≤M n := by
    intro n
    have habs : |ordinary C a n-d|≤1 := by
      rw [abs_le]
      constructor <;> linarith [(ordinary_bounds C a ha n).1,(ordinary_bounds C a ha n).2,hd.1,hd.2]
    have hβ := gamma_nonneg C t ht.le n
    have hm := mass_nonneg C t ht.le n
    have hm' := mass_nonneg C (t/4) (by positivity) n
    rcases lt_or_ge (t*C.H n) l with hlow|hlow
    · have hsmall := gamma_le_small C ht.le hlow.le
      unfold M
      nlinarith [mul_le_of_le_one_right hβ habs,mul_nonneg he hβ,mul_nonneg hk hm']
    · rcases le_or_gt (t*C.H n) u with hu|hu
      · unfold M
        nlinarith [mul_le_mul_of_nonneg_left (hmid n hlow hu) hβ,mul_nonneg hl hm,mul_nonneg hk hm']
      · have hlarge := gamma_le_large C ht.le hu.le
        change gammaWeight C t n≤k*mass C (t/4) n at hlarge
        unfold M
        nlinarith [mul_le_of_le_one_right hβ habs,mul_nonneg he hβ,mul_nonneg hl hm]
  have hA := abel_hasSum C h0 a ha t ht
  have hB := (gamma_hasSum C h0 t ht).mul_left d
  have hhi : ∀ n, gammaWeight C t n*ordinary C a n≤d*gammaWeight C t n+M n := by
    intro n
    have hx := le_abs_self (ordinary C a n-d)
    nlinarith [mul_le_mul_of_nonneg_left hx (gamma_nonneg C t ht.le n),hpoint n]
  have hlo : ∀ n, d*gammaWeight C t n≤gammaWeight C t n*ordinary C a n+M n := by
    intro n
    have hx := neg_le_abs (ordinary C a n-d)
    nlinarith [mul_le_mul_of_nonneg_left hx (gamma_nonneg C t ht.le n),hpoint n]
  have hh := hA.summable.tsum_le_tsum hhi (hB.add hM).summable
  have hll := hB.summable.tsum_le_tsum hlo (hA.add hM).summable
  rw [hA.tsum_eq,(hB.add hM).tsum_eq] at hh
  rw [hB.tsum_eq,(hA.add hM).tsum_eq] at hll
  have hsum : e*Delta C oneSeq t+l*survival C t 0+k*survival C (t/4) 0
      ≤e*Delta C oneSeq t+l+k := by
    nlinarith [mul_le_of_le_one_right hl (survival_le_one C t ht.le 0),
      mul_le_of_le_one_right hk (survival_le_one C (t/4) (by positivity) 0)]
  change |Delta C a t-d*Delta C oneSeq t|≤e*Delta C oneSeq t+l+k
  rw [abs_le]
  constructor <;> linarith

theorem small_tail (l e : ℝ) (he : 0<e) : ∃ u>l, 8*exp (-u/4)<e := by
  have hdiv : Tendsto (fun u : ℝ => u/4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hh : Tendsto (fun u : ℝ => 8*exp (-u/4)) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv).const_mul 8
    simpa [Function.comp_def,neg_div] using hh
  exact ((eventually_gt_atTop l).and (hh.eventually (Iio_mem_nhds he))).exists

theorem plateau_close (C : Clock) (h0 : C.H 0=0) (hf : FineClock C)
    (a : ℕ→ℝ) (ha : UnitSeq a) {d : ℝ} (hd : d∈Icc (0:ℝ) 1) (hp : Plateau C a d)
    {e δ : ℝ} (he : 0<e) (hδ : 0<δ) :
    ∃ t, 0<t ∧ t<δ ∧ |Delta C a t-d|<e := by
  obtain ⟨δ1,hδ1,hsmall⟩ := eventually_pos_radius
    ((Metric.tendsto_nhds.mp (Delta_one_tendsto C hf)) (e/4) (by positivity))
  let l := e/8
  have hl : 0<l := by positivity
  obtain ⟨u,hu,htail⟩ := small_tail l l hl
  let M := 1+1/δ+1/δ1
  have hM : 0<M := by positivity
  obtain ⟨y,hy,hwin⟩ := hp l hl u hu l hl M hM
  have hy0 : 0<y := hM.trans hy
  let t := 1/y
  have ht : 0<t := by positivity
  have htδ : t<δ := by
    apply (div_lt_iff₀ hy0).mpr
    have hh : 1/δ<y := by dsimp [M] at hy; linarith [show 0<1/δ1 by positivity]
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hh
  have htδ1 : t<δ1 := by
    apply (div_lt_iff₀ hy0).mpr
    have hh : 1/δ1<y := by dsimp [M] at hy; linarith [show 0<1/δ by positivity]
    simpa [mul_comm] using (div_lt_iff₀ hδ1).mp hh
  have ht' : t*y=1 := one_div_mul_cancel hy0.ne'
  have hwin' : ∀ n, l≤t*C.H n → t*C.H n≤u → |ordinary C a n-d|≤l := by
    intro n hn1 hn2
    apply hwin n
    · nlinarith [mul_le_mul_of_nonneg_right hn1 hy0.le,congrArg (fun z => z*C.H n) ht']
    · nlinarith [mul_le_mul_of_nonneg_right hn2 hy0.le,congrArg (fun z => z*C.H n) ht']
  have hh := weighted_window_bound C h0 a ha d l u l t hd hl.le hl.le ht hwin'
  have hh' : |Delta C a t-d*Delta C oneSeq t|≤l+l+8*exp (-u/4) := by
    nlinarith [mul_le_of_le_one_right hl.le (Delta_bounds C oneSeq oneUnit t ht).2]
  have hx := hsmall t ht htδ1
  rw [Real.dist_eq] at hx
  have hx' : |d*(Delta C oneSeq t-1)|≤|Delta C oneSeq t-1| := by
    rw [abs_mul,abs_of_nonneg hd.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hd.2
  refine ⟨t,ht,htδ,?_⟩
  have hsplit : Delta C a t-d =
      (Delta C a t-d*Delta C oneSeq t)+d*(Delta C oneSeq t-1) := by ring
  rw [hsplit]
  have htri := abs_add_le (Delta C a t-d*Delta C oneSeq t) (d*(Delta C oneSeq t-1))
  dsimp [l] at hh' htail
  linarith

theorem plateau_suffices (C : Clock) (h0 : C.H 0=0) (hf : FineClock C)
    (a : ℕ→ℝ) (ha : UnitSeq a) {d : ℝ} (hd : d∈Icc (0:ℝ) 1) (hp : Plateau C a d) :
    d≤limsup (Delta C a) posZero := by
  by_contra! h
  let e := (d-limsup (Delta C a) posZero)/4
  have he : 0<e := by dsimp [e]; linarith
  obtain ⟨δ,hδ,hu⟩ := eventually_pos_radius (upper_Delta (C:=C) ha e he)
  obtain ⟨t,ht,htδ,hh⟩ := plateau_close C h0 hf a ha hd hp he hδ
  have hh' := abs_lt.mp hh
  have hU := hu t ht htδ
  dsimp [e] at hh' hU
  linarith

end
end Density
