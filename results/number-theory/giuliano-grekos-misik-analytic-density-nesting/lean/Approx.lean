import Limits

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

/-- Two clocks have asymptotically equal increments and compatible endpoint
    values. The one-cell offset is necessary for endpoint rectangles. -/
def NearClock (C D : Clock) : Prop :=
  ∀ ε>0, ε<1 → ∃ N : ℕ, ∀ n≥N,
    step C n≤(1+ε)*step D n ∧ step D n≤(1+ε)*step C n ∧
    (1-ε)*D.H (n+1)≤C.H (n+1) ∧ (1-ε)*C.H (n+1)≤D.H n

def FineClock (C : Clock) : Prop :=
  ∀ ε>0, ∃ N : ℕ, ∀ n≥N, (1-ε)*C.H (n+1)≤C.H n

theorem near_self (C : Clock) (h : FineClock C) : NearClock C C := by
  intro ε hε hε1
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun n hn => ⟨?_,?_,?_,hN n hn⟩⟩ <;>
    nlinarith [(step_pos C n).le,C.nonneg (n+1)]

/-- Tail comparison of series, with an explicit finite-prefix error. -/
theorem sum_compare_tail {u v : ℕ→ℝ} (su : Summable u) (sv : Summable v)
    (hv : ∀ n, 0≤v n) {K M : ℝ} (hK : 0≤K) {N : ℕ}
    (hhead : (∑ n∈range N,u n)≤M) (htail : ∀ n≥N, u n≤K*v n) :
    (∑' n,u n)≤K*(∑' n,v n)+M := by
  have su' := (summable_nat_add_iff N).mpr su
  have sv' := (summable_nat_add_iff N).mpr sv
  have ht := su'.tsum_le_tsum (fun n => htail (n+N) (by omega)) (sv'.mul_left K)
  rw [tsum_mul_left] at ht
  have hu := su.sum_add_tsum_nat_add N
  have hv' := sv.sum_add_tsum_nat_add N
  have hnon : 0≤∑ n∈range N,v n := sum_nonneg fun n _ => hv n
  have hv'' : (∑' n,v (n+N))≤∑' n,v n := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hv'' hK]

theorem rate_prefix_bound (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a)
    (t : ℝ) (ht : 0<t) (N : ℕ) :
    (∑ n∈range N,rateWeight C t n*a n) ≤ t*(∑ n∈range N,step C n) := by
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  unfold rateWeight
  have ht' : 0≤t*step C n := mul_nonneg ht.le (step_pos C n).le
  calc
    _ ≤ t*step C n*survival C t (n+1) :=
      mul_le_of_le_one_right (mul_nonneg ht' (survival_pos C t _).le) (ha n).2
    _ ≤ _ := mul_le_of_le_one_right ht' (survival_le_one C t ht.le _)

theorem mass_prefix_bound (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a)
    (t : ℝ) (ht : 0<t) (N : ℕ) :
    (∑ n∈range N,mass C t n*a n) ≤ t*(∑ n∈range N,step C n) := by
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  calc
    _ ≤ mass C t n := mul_le_of_le_one_right (mass_nonneg C t ht.le n) (ha n).2
    _ ≤ t*step C n*survival C t n := mass_le_left C t ht.le n
    _ ≤ t*step C n := mul_le_of_le_one_right (mul_nonneg ht.le (step_pos C n).le)
      (survival_le_one C t ht.le n)

theorem delta_tail_compare (C D : Clock) (a : ℕ→ℝ) (ha : UnitSeq a)
    {ε t : ℝ} (hε : 0<ε) (hε1 : ε<1) (ht : 0<t) {N : ℕ}
    (hN : ∀ n≥N, step C n≤(1+ε)*step D n ∧ (1-ε)*D.H (n+1)≤C.H (n+1)) :
    Delta C a t ≤ ((1+ε)/(1-ε))*Q D a ((1-ε)*t)+t*(∑ n∈range N,step C n) := by
  have hs : 0<(1-ε)*t := mul_pos (sub_pos.mpr hε1) ht
  have hK : 0≤(1+ε)/(1-ε) := div_nonneg (by linarith) (by linarith)
  apply sum_compare_tail (weighted_rate_summable C a ha t ht)
    (weighted_mass_summable D a ha _ hs)
    (fun n => mul_nonneg (mass_nonneg D _ hs.le n) (ha n).1) hK
    (rate_prefix_bound C a ha t ht N)
  intro n hn
  obtain ⟨hw,hH⟩ := hN n hn
  have hsurv : survival C t (n+1)≤survival D ((1-ε)*t) (n+1) := by
    unfold survival
    apply exp_le_exp.mpr
    nlinarith
  have h1 : t*step C n*survival C t (n+1) ≤
      t*((1+ε)*step D n)*survival D ((1-ε)*t) (n+1) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hw ht.le
    · exact hsurv
    · exact (survival_pos C t _).le
    · positivity [step_pos D n]
  have h2 : (1+ε)/(1-ε)*rateWeight D ((1-ε)*t) n =
      t*((1+ε)*step D n)*survival D ((1-ε)*t) (n+1) := by
    unfold rateWeight
    field_simp [ne_of_gt (sub_pos.mpr hε1)]
    <;> ring
  calc
    _ ≤ (((1+ε)/(1-ε))*rateWeight D ((1-ε)*t) n)*a n := by
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (ha n).1
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate_le_mass D _ hs.le n) hK) (ha n).1

theorem Q_tail_compare (C D : Clock) (a : ℕ→ℝ) (ha : UnitSeq a)
    {ε t : ℝ} (hε : 0<ε) (hε1 : ε<1) (ht : 0<t) {N : ℕ}
    (hN : ∀ n≥N, step D n≤(1+ε)*step C n ∧ (1-ε)*C.H (n+1)≤D.H n) :
    Q D a t ≤ ((1+ε)/(1-ε))*Delta C a ((1-ε)*t)+t*(∑ n∈range N,step D n) := by
  have hs : 0<(1-ε)*t := mul_pos (sub_pos.mpr hε1) ht
  have hK : 0≤(1+ε)/(1-ε) := div_nonneg (by linarith) (by linarith)
  apply sum_compare_tail (weighted_mass_summable D a ha t ht)
    (weighted_rate_summable C a ha _ hs)
    (fun n => mul_nonneg (rateWeight_nonneg C _ hs.le n) (ha n).1) hK
    (mass_prefix_bound D a ha t ht N)
  intro n hn
  obtain ⟨hw,hH⟩ := hN n hn
  have hsurv : survival D t n≤survival C ((1-ε)*t) (n+1) := by
    unfold survival
    apply exp_le_exp.mpr
    nlinarith
  have h1 : t*step D n*survival D t n ≤
      t*((1+ε)*step C n)*survival C ((1-ε)*t) (n+1) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hw ht.le
    · exact hsurv
    · exact (survival_pos D t _).le
    · positivity [step_pos C n]
  have h2 : (1+ε)/(1-ε)*rateWeight C ((1-ε)*t) n =
      t*((1+ε)*step C n)*survival C ((1-ε)*t) (n+1) := by
    unfold rateWeight
    field_simp [ne_of_gt (sub_pos.mpr hε1)]
    <;> ring
  calc
    _ ≤ (t*step D n*survival D t n)*a n :=
      mul_le_mul_of_nonneg_right (mass_le_left D t ht.le n) (ha n).1
    _ ≤ _ := by
      rw [← mul_assoc,h2]
      exact mul_le_mul_of_nonneg_right h1 (ha n).1

theorem factor_small {e ε : ℝ} (he : 0<e) (he1 : e≤1/2) (he2 : e≤ε/8) :
    (1+e)/(1-e)≤1+ε/2 := by
  apply (div_le_iff₀ (by linarith : 0<1-e)).mpr
  have hε : 0≤ε := by linarith
  nlinarith

theorem near_smallUpper (C D : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (h : NearClock C D) :
    SmallUpper (Delta C a) (Q D a) ∧ SmallUpper (Q D a) (Delta C a) := by
  constructor
  · intro ε hε
    let e := min (1/4:ℝ) (ε/8)
    have he : 0<e := lt_min (by norm_num) (by positivity)
    have he1 : e<1 := (min_le_left _ _).trans_lt (by norm_num)
    have hf := factor_small he ((min_le_left _ _).trans (by norm_num)) (min_le_right _ _)
    obtain ⟨N,hN⟩ := h e he he1
    refine ⟨1-e,by linarith,?_⟩
    have hh := constant_mul_zero (∑ n∈range N,step C n)
    have hp : ∀ᶠ t in posZero, t*(∑ n∈range N,step C n)<ε/2 := by
      simpa [mul_comm] using hh.eventually (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity))
    filter_upwards [pos_eventually,hp] with t ht ht'
    have hcomp := delta_tail_compare C D a ha he he1 ht
      (fun n hn => ⟨(hN n hn).1,(hN n hn).2.2.1⟩)
    have hs : 0<(1-e)*t := mul_pos (sub_pos.mpr he1) ht
    have hq := Q_bounds D a ha ((1-e)*t) hs
    have hq1 := hq.2.trans (survival_le_one D _ hs.le 0)
    nlinarith [mul_le_mul_of_nonneg_right hf hq.1]
  · intro ε hε
    let e := min (1/4:ℝ) (ε/8)
    have he : 0<e := lt_min (by norm_num) (by positivity)
    have he1 : e<1 := (min_le_left _ _).trans_lt (by norm_num)
    have hf := factor_small he ((min_le_left _ _).trans (by norm_num)) (min_le_right _ _)
    obtain ⟨N,hN⟩ := h e he he1
    refine ⟨1-e,by linarith,?_⟩
    have hh := constant_mul_zero (∑ n∈range N,step D n)
    have hp : ∀ᶠ t in posZero, t*(∑ n∈range N,step D n)<ε/2 := by
      simpa [mul_comm] using hh.eventually (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity))
    filter_upwards [pos_eventually,hp] with t ht ht'
    have hcomp := Q_tail_compare C D a ha he he1 ht
      (fun n hn => ⟨(hN n hn).2.1,(hN n hn).2.2.2⟩)
    have hs : 0<(1-e)*t := mul_pos (sub_pos.mpr he1) ht
    have hd := Delta_bounds C a ha ((1-e)*t) hs
    nlinarith [mul_le_mul_of_nonneg_right hf hd.1]

theorem SmallUpper.reverseLower {f g : ℝ→ℝ} (hfg : SmallUpper f g) {x : ℝ}
    (hl : Lower posZero f x) : Lower posZero g x := by
  intro ε hε
  obtain ⟨c,hc,hh⟩ := hfg (ε/2) (by positivity)
  have hc' : 0<1/c := by positivity
  have hh' := (mul_posZero (1/c) hc').eventually hh
  have hl' := (mul_posZero (1/c) hc').eventually (hl (ε/2) (by positivity))
  filter_upwards [hh',hl'] with t ht ht'
  change f ((1/c)*t)≤g (c*((1/c)*t))+ε/2 at ht
  have he : c*(1/c*t)=t := by field_simp <;> ring
  rw [he] at ht
  linarith

theorem lower_upper_tendsto {ι : Type*} {l : Filter ι} {f : ι→ℝ} {x : ℝ}
    (hl : Lower l f x) (hu : Upper l f x) : Tendsto f l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl (ε/2) (by positivity),hu (ε/2) (by positivity)] with i hi hi'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem Delta_one_tendsto (C : Clock) (h : FineClock C) :
    Tendsto (Delta C oneSeq) posZero (𝓝 1) := by
  have hl : Lower posZero (Q C oneSeq) 1 := by
    intro ε hε
    have hh : ∀ᶠ t in posZero, 1-ε < Q C oneSeq t :=
      (Q_one_tendsto C).eventually (Ioi_mem_nhds (show (1-ε:ℝ)<1 by linarith))
    exact hh.mono fun _ hx => hx.le
  have hl' := (near_smallUpper C C oneSeq oneUnit (near_self C h)).2.reverseLower hl
  have hu : Upper posZero (Delta C oneSeq) 1 := by
    intro ε hε
    exact pos_eventually.mono (fun t ht => (Delta_bounds C oneSeq oneUnit t ht).2.trans (by linarith))
  exact lower_upper_tendsto hl' hu

/-- Uniform in the selected set: the error is bounded by the mass lost by
    the endpoint rectangles for the whole clock. -/
theorem Delta_Q_gap (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (t : ℝ) (ht : 0<t) :
    0≤Q C a t-Delta C a t ∧
    Q C a t-Delta C a t≤Q C oneSeq t-Delta C oneSeq t := by
  refine ⟨sub_nonneg.mpr (Delta_le_Q C a ha t ht).2,?_⟩
  have hq := Q_compl C a ha t ht
  have hd := Delta_compl C a ha t ht
  have he := (Delta_le_Q C (compl a) (compl_unit a ha) t ht).2
  linarith

theorem Delta_Q_close (C : Clock) (h : FineClock C) (a : ℕ→ℝ) (ha : UnitSeq a) :
    Tendsto (fun t => Delta C a t-Q C a t) posZero (𝓝 0) := by
  have hb : Tendsto (fun t => Q C oneSeq t-Delta C oneSeq t) posZero (𝓝 0) := by
    simpa using (Q_one_tendsto C).sub (Delta_one_tendsto C h)
  apply squeeze_zero_norm' _ hb
  filter_upwards [pos_eventually] with t ht
  have he := Delta_Q_gap C a ha t ht
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith [he.1])]
  linarith [he.2]

end
end Density
