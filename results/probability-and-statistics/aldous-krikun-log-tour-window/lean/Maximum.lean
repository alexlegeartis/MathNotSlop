import Window
import Fit
import LogFloor
import Geometric
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
/-- A cheap cycle with at least k vertices. Note the existential over every size,
    not a shortcut to exactly k, which could increase the average. -/
def MaxEvent (d : ℕ) (s a : ℝ) (k : ℕ) : Set (Config d) :=
  ⋃ n : ℕ, CEvent d s (k+n) (a*(k+n:ℕ))
def maxP (s a : ℝ) (k : ℕ) := μ.real (MaxEvent d s a k)
lemma max_meas (hPPP : PPPBasic μ) (s a : ℝ) (k : ℕ) : MeasurableSet (MaxEvent d s a k) :=
  MeasurableSet.iUnion (fun n => hPPP.cycle_meas s (k+n) (a*(k+n:ℕ)))
lemma max_nonneg (s a : ℝ) (k : ℕ) : 0≤maxP μ s a k := measureReal_nonneg
lemma max_le_one (s a : ℝ) (k : ℕ) : maxP μ s a k≤1 := measureReal_le_one
lemma tour_le_max (s a : ℝ) (k : ℕ) : tourP μ s k a≤maxP μ s a k := by
  apply measureReal_mono (h₂:=measure_ne_top μ _)
  intro x hx
  unfold MaxEvent
  exact Set.mem_iUnion.mpr ⟨0,by simpa using hx⟩
lemma max_mono_cost (s : ℝ) (k : ℕ) {a b : ℝ} (hab : a≤b) : maxP μ s a k≤maxP μ s b k := by
  apply measureReal_mono (h₂:=measure_ne_top μ _)
  intro S hs
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hs
  exact Set.mem_iUnion.mpr ⟨n,cycle_mono hn subset_rfl (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))⟩
lemma measureReal_iUnion_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (E : ℕ→Set Ω) (f : ℕ→ℝ) (hf : ∀ n,0≤f n) (hs : Summable f)
    (h : ∀ n,ν.real (E n)≤f n) : ν.real (⋃ n,E n)≤∑' n,f n := by
  have h₁ : ∀ n,ν (E n)≤ENNReal.ofReal (f n) := by
    intro n
    rw [←ENNReal.ofReal_toReal (measure_ne_top ν (E n))]
    exact ENNReal.ofReal_le_ofReal (h n)
  have H := (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum h₁)
  rw [←ENNReal.ofReal_tsum_of_nonneg hf hs] at H
  have hh : 0≤∑' n,f n := tsum_nonneg hf
  simpa only [Measure.real,ENNReal.toReal_ofReal hh] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H
lemma rate_right_above {c : ℝ} {J : ℝ→ℝ} (hR : RateData c J) {a t : ℝ} (ha : a∈Ioo 0 c)
    (ht : t<rate J a) : ∃ b∈Ioo a c,t<rate J b := by
  have hC : ContinuousAt (rate J) a := (hR.continuous a ha.1).continuousAt (Ioi_mem_nhds ha.1)
  have H : ∀ᶠ b in 𝓝 a,t<rate J b := hC.tendsto.eventually_const_lt ht
  have hI : ∀ᶠ b in 𝓝[>] a,b∈Ioo a c := Ioo_mem_nhdsGT ha.2
  exact (hI.and (H.filter_mono nhdsWithin_le_nhds)).exists
/-- Upper tail of the largest cheap tour, using a countable union and exact
    shifted geometric sum, regardless of how large the tour could be. -/
theorem max_upper {K v c g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hA : AKOpen μ c) (hV : VergesData μ g J) {side : ℕ→ℝ}
    (hside : Tendsto side atTop atTop) {a b : ℝ} (ha : a∈Ioo 0 c) (hb : 0<b)
    (ht : 1/b<rate J a) :
    Tendsto (fun n => maxP μ (side n) a ⌊b*Real.log (Vol d side n)⌋₊) atTop (𝓝 0) := by
  let M := fun n => ⌊b*Real.log (Vol d side n)⌋₊
  obtain ⟨a',haa',hI⟩ := rate_right_above (rateData μ hA hV) ha ht
  obtain ⟨r,htr,hri⟩ := exists_between hI
  have hr : 0<r := (one_div_pos.mpr hb).trans htr
  have hv := vol_tendsto hd hside
  obtain ⟨hm,hq,hl⟩ := log_floor_window hv hb
  have hm' : Tendsto M atTop atTop := hm
  have hlarge := (eventually_atTop.1 (p_exp_upper μ hPPP hM hd hV (ha.1.trans haa'.1) hri))
  obtain ⟨N,hN⟩ := hlarge
  let D := (2:ℝ)^d/(1-Real.exp (-r))
  have hD : 0<D := div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  apply tail_upper (C:=D) (s:=r) (m_real_tendsto hm') hv hl htr
  filter_upwards [hside.eventually (eventually_ge_atTop 1),hm'.eventually (eventually_ge_atTop N),
    hm'.eventually (eventually_gt_atTop 0),
    (m_real_tendsto hm').eventually (eventually_ge_atTop (2*Real.sqrt d/(a'-a)))] with n hsn hmN hm0 hbig
  refine ⟨max_nonneg μ _ _ _,?_⟩
  have hbound (j : ℕ) : μ.real (CEvent d (side n) (M n+j) (a*(M n+j:ℕ))) ≤
      (2:ℝ)^d*Vol d side n*Real.exp (-r*(M n+j:ℕ)) := by
    have ht' : a*(M n+j:ℕ)+2*Real.sqrt d≤a'*(M n+j:ℕ) := by
      have H := (div_le_iff₀ (sub_pos.mpr haa'.1)).mp hbig
      push_cast
      have H' : 0 ≤ (a'-a)*(j:ℝ) := mul_nonneg (sub_nonneg.mpr haa'.1.le) (Nat.cast_nonneg _)
      linarith
    exact (upper_grid μ hPPP hsn (by omega) ht').trans
      (mul_le_mul_of_nonneg_left (hN _ (by omega)) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)))
  obtain ⟨hSum,hEq⟩ := geometric_window hr (M n) ((2:ℝ)^d*Vol d side n)
  have H := measureReal_iUnion_bound μ _ _ (fun j => by unfold Vol; positivity) hSum hbound
  rw [hEq] at H
  unfold maxP MaxEvent D
  apply H.trans_eq
  ring
/-- Lower tail: a cheap cycle of floor(b log V) vertices already suffices. -/
theorem max_lower {K v c g : ℝ} {J : ℝ→ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (hA : AKOpen μ c) (hV : VergesData μ g J) {side : ℕ→ℝ}
    (hside : Tendsto side atTop atTop) {a b : ℝ} (ha : a∈Ioo 0 c) (hb : 0<b)
    (ht : rate J a<1/b) :
    Tendsto (fun n => maxP μ (side n) a ⌊b*Real.log (Vol d side n)⌋₊) atTop (𝓝 1) := by
  let M := fun n => ⌊b*Real.log (Vol d side n)⌋₊
  obtain ⟨hm,hq,hl⟩ := log_floor_window (vol_tendsto hd hside) hb
  obtain ⟨t,hat,htb⟩ := exists_between ht
  have hfit := (fit_from_log hd hside hq).2 a ha.1
  have H := high_cut μ hPPP hM hd hV hside hm (hl.eventually_const_lt htb |>.mono fun n hn => hn.le) ha.1 hat hfit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le H tendsto_const_nhds
    (fun n => tour_le_max μ _ _ _) (fun n => max_le_one μ _ _ _)
end
end AK
