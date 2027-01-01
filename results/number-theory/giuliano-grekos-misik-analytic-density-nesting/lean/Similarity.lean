import Weights

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

def normalized (C : Clock) : Clock where
  H n := C.H n - C.H 0
  nonneg n := sub_nonneg.mpr (C.mono.monotone (Nat.zero_le n))
  mono := fun _ _ h => sub_lt_sub_right (C.mono h) _
  top := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [C.top.eventually (eventually_ge_atTop (b+C.H 0))] with n hn
    linarith

@[simp] theorem normalized_zero (C : Clock) : (normalized C).H 0 = 0 := sub_self _
@[simp] theorem normalized_step (C : Clock) (n : ℕ) : step (normalized C) n = step C n := by
  unfold step normalized; ring

def model (q : ℝ) (hq : 0≤q) : Clock :=
  if h : 0<q then normalized (powerClock q h) else logClock

theorem model_H_pos {q : ℝ} (hq : 0≤q) (h : 0<q) (n : ℕ) :
    (model q hq).H n = (((n:ℝ)+1)^q-1)/q := by
  simp only [model,h,dif_pos,normalized,powerClock,Nat.cast_zero,zero_add,one_rpow]
  ring

theorem model_H_zero (hq : 0≤(0:ℝ)) (n : ℕ) :
    (model 0 hq).H n = log ((n:ℝ)+1) := by simp [model,logClock]

@[simp] theorem model_zero (q : ℝ) (hq : 0≤q) : (model q hq).H 0=0 := by
  unfold model; split
  · exact normalized_zero _
  · simp [logClock]

theorem model_ratio (q : ℝ) (hq : 0≤q) :
    Tendsto (fun n => step (model q hq) n/weight (q-1) n) atTop (𝓝 1) := by
  rcases hq.eq_or_lt with h|h
  · subst q; simpa [model] using log_step_ratio
  · simpa [model,h] using power_step_ratio q h

theorem step_bound (C D : Clock)
    (h : Tendsto (fun n => step D n/step C n) atTop (𝓝 1)) {e : ℝ} (he : 0<e) :
    ∀ᶠ n in atTop, |step D n-step C n|≤e*step C n := by
  filter_upwards [(Metric.tendsto_nhds.mp h) e he] with n hn
  rw [Real.dist_eq] at hn
  have hm := mul_lt_mul_of_pos_right hn (step_pos C n)
  have heq : |step D n/step C n-1| * step C n = |step D n-step C n| := by
    calc
      _ = |step D n/step C n-1| * |step C n| := by rw [abs_of_pos (step_pos C n)]
      _ = |(step D n/step C n-1)*step C n| := (abs_mul _ _).symm
      _ = _ := by rw [sub_mul,div_mul_cancel₀ _ (step_pos C n).ne',one_mul]
  rw [heq] at hm
  exact hm.le

theorem cumulative_bound (C D : Clock) {e : ℝ} {N : ℕ}
    (h : ∀ n≥N, |step D n-step C n|≤e*step C n) :
    ∀ m : ℕ, |D.H (N+m)-C.H (N+m)|≤|D.H N-C.H N|+e*(C.H (N+m)-C.H N) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ]
    have hs := h (N+m) (by omega)
    have he : D.H (N+m+1)-C.H (N+m+1) =
        (D.H (N+m)-C.H (N+m))+(step D (N+m)-step C (N+m)) := by unfold step; ring
    rw [he]
    calc
      _ ≤ |D.H (N+m)-C.H (N+m)|+|step D (N+m)-step C (N+m)| := abs_add_le _ _
      _ ≤ _ := by unfold step at hs ⊢; change _ ≤ |D.H N-C.H N|+e*(C.H (N+m+1)-C.H N); linarith

theorem cumulative_close (C D : Clock)
    (h : Tendsto (fun n => step D n/step C n) atTop (𝓝 1)) {e : ℝ} (he : 0<e) :
    ∀ᶠ n in atTop, |D.H n-C.H n|≤e*C.H n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (step_bound C D h (show 0<e/2 by positivity))
  filter_upwards [eventually_ge_atTop N, C.top.eventually (eventually_ge_atTop (2*|D.H N-C.H N|/e))] with n hn hlarge
  have hh := cumulative_bound C D hN (n-N)
  rw [Nat.add_sub_of_le hn] at hh
  have he' := (div_le_iff₀ he).mp hlarge
  nlinarith [mul_nonneg (show 0≤e/2 by positivity) (C.nonneg N)]

theorem fine_of_small_step (C : Clock)
    (h : ∀ e>0, ∀ᶠ n in atTop, step C n≤e*C.H n) : FineClock C := by
  intro e he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h e he)
  refine ⟨N,fun n hn => ?_⟩
  have hh := hN n hn
  unfold step at hh
  nlinarith [mul_le_mul_of_nonneg_left (C.mono.monotone (Nat.le_succ n)) he.le]

theorem power_normalized_fine (q : ℝ) (hq : 0<q) : FineClock (normalized (powerClock q hq)) := by
  apply fine_of_small_step
  intro e he
  have hh : ∀ᶠ n in atTop, step (powerClock q hq) n/weight (q-1) n < 2 :=
    (power_step_ratio q hq).eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2))
  filter_upwards [hh,(powerClock q hq).top.eventually (eventually_ge_atTop (2/q)),
    natPlus_top.eventually (eventually_ge_atTop (4*q/e))] with n hn hn' hx
  have hw : step (powerClock q hq) n ≤ 2*weight (q-1) n :=
    ((div_lt_iff₀ (weight_pos (q-1) n)).mp hn).le
  have heq : weight (q-1) n*((n:ℝ)+1)=q*(powerClock q hq).H n := by
    unfold weight powerClock
    rw [← rpow_add_one (by positivity : 0<((n:ℝ)+1)).ne']
    have hh : q-1+1=q := by ring
    rw [hh]
    field_simp [hq.ne']
  have hb : 4*q≤((n:ℝ)+1)*e := by simpa [mul_comm] using (div_le_iff₀ he).mp hx
  have hfour : 4*weight (q-1) n≤e*(powerClock q hq).H n := by
    apply (le_of_mul_le_mul_left ?_ hq)
    calc
      q*(4*weight (q-1) n) = (4*q)*weight (q-1) n := by ring
      _ ≤ (((n:ℝ)+1)*e)*weight (q-1) n := mul_le_mul_of_nonneg_right hb (weight_pos (q-1) n).le
      _ = q*(e*(powerClock q hq).H n) := by nlinarith [congrArg (fun x => e*x) heq]
  have hbase : (powerClock q hq).H 0=1/q := by simp [powerClock]
  rw [normalized_step]
  change step (powerClock q hq) n≤e*((powerClock q hq).H n-(powerClock q hq).H 0)
  rw [hbase]
  have htwo : 2/q=2*(1/q) := by ring
  rw [htwo] at hn'
  have hhalf : (powerClock q hq).H n / 2 ≤ (powerClock q hq).H n - 1/q := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hhalf he.le]

theorem log_fine : FineClock logClock := by
  apply fine_of_small_step
  intro e he
  have hh : ∀ᶠ n in atTop, step logClock n/weight (-1) n<2 :=
    log_step_ratio.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2))
  filter_upwards [hh,logClock.top.eventually (eventually_ge_atTop (2/e))] with n hn hn'
  have hw : step logClock n≤2*weight (-1) n := ((div_lt_iff₀ (weight_pos _ _)).mp hn).le
  have hw1 : weight (-1) n≤1 := by
    unfold weight
    rw [rpow_neg_one,← one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have he' := (div_le_iff₀ he).mp hn'
  nlinarith

theorem model_fine (q : ℝ) (hq : 0≤q) : FineClock (model q hq) := by
  unfold model
  split
  · exact power_normalized_fine q ‹0<q›
  · exact log_fine

theorem ratio_near_and_fine (C D : Clock)
    (h : Tendsto (fun n => step D n/step C n) atTop (𝓝 1))
    (hf : FineClock D) : NearClock C D ∧ FineClock C := by
  have common : ∀ ε>0, ε<1 → ∃ N : ℕ, ∀ n≥N,
      (1-ε)*D.H (n+1)≤C.H (n+1) ∧ (1-ε)*C.H (n+1)≤D.H n ∧
      (1-ε)*C.H (n+1)≤C.H n ∧
      step C n≤(1+ε)*step D n ∧ step D n≤(1+ε)*step C n := by
    intro ε hε hε1
    let e := ε/4
    have he : 0<e := by positivity
    have he1 : e<1 := by dsimp [e]; linarith
    obtain ⟨N1,hN1⟩ := eventually_atTop.mp (cumulative_close C D h he)
    obtain ⟨N2,hN2⟩ := eventually_atTop.mp (step_bound C D h he)
    obtain ⟨N3,hN3⟩ := hf e he
    refine ⟨max (max N1 N2) N3,fun n hn => ?_⟩
    have hn1 : N1≤n := by omega
    have hn2 : N2≤n := by omega
    have hn3 : N3≤n := by omega
    have ha := abs_le.mp (hN1 n hn1)
    have hb := abs_le.mp (hN1 (n+1) (by omega))
    have hc := abs_le.mp (hN2 n hn2)
    have hd := hN3 n hn3
    have h1 : (1-e)*C.H (n+1)≤D.H (n+1) := by linarith [hb.1]
    have h2 : D.H n≤(1+e)*C.H n := by linarith [ha.2]
    have h3 : D.H (n+1)≤(1+e)*C.H (n+1) := by linarith [hb.2]
    have h4 : (1-e)*step C n≤step D n := by linarith [hc.1]
    have heq1 : (1-ε)*(1+e)≤1 := by dsimp [e]; nlinarith
    have heq2 : 1-ε≤(1-e)^2 := by dsimp [e]; nlinarith
    have heq3 : (1-ε)*(1+e)≤(1-e)^2 := by dsimp [e]; nlinarith
    have heq4 : 1≤(1+ε)*(1-e) := by dsimp [e]; nlinarith [mul_pos hε (sub_pos.mpr hε1)]
    have hD : (1-e)^2*C.H (n+1)≤D.H n := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤1-e by linarith)]
    refine ⟨?_,?_,?_,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hε1.le),
        mul_le_mul_of_nonneg_right heq1 (C.nonneg (n+1))]
    · exact (mul_le_mul_of_nonneg_right heq2 (C.nonneg (n+1))).trans hD
    · have hhh := mul_le_mul_of_nonneg_right heq3 (C.nonneg (n+1))
      have hc' : (1+e)*((1-ε)*C.H (n+1))≤(1+e)*C.H n := by nlinarith
      exact le_of_mul_le_mul_left hc' (by linarith)
    · nlinarith [mul_le_mul_of_nonneg_left h4 (show 0≤1+ε by linarith),
        mul_le_mul_of_nonneg_right heq4 (step_pos C n).le]
    · nlinarith [hc.2, mul_le_mul_of_nonneg_right (show e≤ε by dsimp [e]; linarith) (step_pos C n).le]
  constructor
  · intro ε he he1
    obtain ⟨N,hN⟩ := common ε he he1
    exact ⟨N,fun n hn => ⟨(hN n hn).2.2.2.1,(hN n hn).2.2.2.2,(hN n hn).1,(hN n hn).2.1⟩⟩
  · intro ε he
    by_cases hε : ε<1
    · obtain ⟨N,hN⟩ := common ε he hε
      exact ⟨N,fun n hn => (hN n hn).2.2.1⟩
    · exact ⟨0,fun n _ => (mul_nonpos_of_nonpos_of_nonneg (by linarith) (C.nonneg (n+1))).trans (C.nonneg n)⟩

theorem actual_near_and_fine (α : ℝ) (hα : -1≤α) :
    NearClock (actualClock α hα) (model (α+1) (by linarith)) ∧ FineClock (actualClock α hα) := by
  apply ratio_near_and_fine
  · convert model_ratio (α+1) (by linarith) using 1
    funext n
    rw [step_actual,add_sub_cancel_right]
  · exact model_fine _ _

end
end Density
