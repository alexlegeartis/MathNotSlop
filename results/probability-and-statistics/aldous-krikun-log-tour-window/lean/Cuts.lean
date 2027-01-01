import BinMaximum
import Attainment
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
/-- Extended-real average (division of finite values, +∞ unchanged). -/
def minAverageCost {X : Type*} [MetricSpace X] (S : Set X) (hs : S.Finite) (m : ℕ) : WithTop ℝ :=
  (minCost S hs m).map (fun x : ℝ => x/m)

lemma average_cut {X : Type*} [MetricSpace X] {S : Set X} (hs : S.Finite)
    {m : ℕ} (hm : 0<m) (a : ℝ) :
    CycleOK S m (a*m) ↔ minAverageCost S hs m≤(a:WithTop ℝ) := by
  rw [cycle_iff_minCost hs]
  unfold minAverageCost
  rcases h : minCost S hs m with _|x
  · change (⊤ : WithTop ℝ) ≤ ((a*m:ℝ):WithTop ℝ) ↔
      (⊤ : WithTop ℝ).map (fun x : ℝ => x/m)≤(a:WithTop ℝ)
    simp only [WithTop.map_top,WithTop.not_top_le_coe]
  · change (↑x : WithTop ℝ) ≤ ((a*m:ℝ):WithTop ℝ) ↔
      (↑x : WithTop ℝ).map (fun x : ℝ => x/m)≤(a:WithTop ℝ)
    simp only [WithTop.map_coe,WithTop.coe_le_coe]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).symm

variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
variable (U : ℕ→ℝ→Measure (Config d))
/-- An exact ratio cut, rather than an asymptotically equivalent rounded cut. -/
lemma max_ratio_cut (S : Config d) (s a b L : ℝ) (hL : 0<L)
    (hs : (S∩Cube d s).Finite) :
    S∈MaxEvent d s a ⌈b*L⌉₊ ↔ b≤(maxSize (S∩Cube d s) hs a:ℝ)/L := by
  rw [MaxEvent,Set.mem_iUnion]
  change (∃ i : ℕ, CycleOK (S∩Cube d s) (⌈b*L⌉₊+i) (a*((⌈b*L⌉₊+i:ℕ):ℝ))) ↔ _
  rw [maxSize_iff hs a,Nat.ceil_le,le_div_iff₀ hL]

lemma maxevent_zero (s a : ℝ) : MaxEvent d s a 0=Set.univ := by
  ext S
  simp only [Set.mem_univ,iff_true,MaxEvent,Set.mem_iUnion]
  exact ⟨0,[],by simp [GoodList],by simp [cycle]⟩

lemma ceil_floor_eventually {V : ℕ→ℝ} (hV : Tendsto V atTop atTop)
    {b b' : ℝ} (hb : 0≤b) (hbb : b<b') :
    ∀ᶠ n in atTop, ⌈b*Real.log (V n)⌉₊≤⌊b'*Real.log (V n)⌋₊ := by
  have H := Real.tendsto_log_atTop.comp hV
  filter_upwards [H.eventually (eventually_ge_atTop (0:ℝ)),
    (H.const_mul_atTop (sub_pos.mpr hbb)).eventually (eventually_ge_atTop (1:ℝ))] with n hn hgap
  change 0≤Real.log (V n) at hn
  change 1≤(b'-b)*Real.log (V n) at hgap
  apply Nat.le_floor
  exact (Nat.ceil_lt_add_one (mul_nonneg hb hn)).le.trans (by linarith)

def SizeLimit (P : ℕ→ℕ→ℝ) (V : ℕ→ℝ) (t : ℝ) : Prop :=
  (∀ b>t, Tendsto (fun n => P n ⌈b*Real.log (V n)⌉₊) atTop (𝓝 0)) ∧
  (∀ b<t, Tendsto (fun n => P n ⌈b*Real.log (V n)⌉₊) atTop (𝓝 1))

lemma floor_to_ceil_cuts {P : ℕ→ℕ→ℝ} {V : ℕ→ℝ} {t : ℝ}
    (hV : Tendsto V atTop atTop) (ht : 0<t)
    (hP : ∀ n k, 0≤P n k ∧ P n k≤1) (hm : ∀ n, Antitone (P n))
    (hzero : ∀ n, P n 0=1)
    (hlo : ∀ b>t,Tendsto (fun n => P n ⌊b*Real.log (V n)⌋₊) atTop (𝓝 0))
    (hhi : ∀ b∈Ioo 0 t,Tendsto (fun n => P n ⌊b*Real.log (V n)⌋₊) atTop (𝓝 1)) :
    SizeLimit P V t := by
  constructor
  · intro b hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hlo b hb) (fun n => (hP _ _).1)
      (fun n => hm n (Nat.floor_le_ceil _))
  · intro b hb
    rcases le_or_gt b 0 with h|h
    · apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).congr'
      filter_upwards [(Real.tendsto_log_atTop.comp hV).eventually (eventually_ge_atTop (0:ℝ))] with n hn
      change 0≤Real.log (V n) at hn
      rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg h hn),hzero]
    · obtain ⟨b',hbb,hbt⟩ := exists_between hb
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hhi b' ⟨h.trans hbb,hbt⟩)
        tendsto_const_nhds ((ceil_floor_eventually hV h.le hbb).mono fun n hn => hm n hn)
        (Eventually.of_forall fun n => (hP _ _).2)

theorem poisson_size_limit {K v c g : ℝ} {J : ℝ→ℝ}
    (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hd : 1≤d)
    (hA : AKOpen μ c) (hV : VergesData μ g J) {side : ℕ→ℝ}
    (hs : Tendsto side atTop atTop) {a : ℝ} (ha : a∈Ioo 0 c) :
    SizeLimit (fun n k => maxP μ (side n) a k) (Vol d side) (1/rate J a) := by
  have hr : 0<rate J a := mul_pos ha.1 ((rateData μ hA hV).above _ (one_div_lt_one_div_of_lt ha.1 ha.2))
  refine floor_to_ceil_cuts (P:=fun n k => maxP μ (side n) a k) (V:=Vol d side)
    (vol_tendsto hd hs) (one_div_pos.mpr hr) 
    (fun n k => ⟨max_nonneg μ (side n) a k,max_le_one μ (side n) a k⟩)
    (fun n _ _ h => max_mono_count μ (side n) a h)
    (fun n => by simp [maxP,maxevent_zero]) ?_ ?_
  · intro b hb
    have H := one_div_lt_one_div_of_lt (one_div_pos.mpr hr) hb
    exact max_upper μ hPPP hM hd hA hV hs ha ((one_div_pos.mpr hr).trans hb) (by simpa [one_div] using H)
  · intro b hb
    have H := one_div_lt_one_div_of_lt hb.1 hb.2
    exact max_lower μ hPPP hM hd hA hV hs ha hb.1 (by simpa [one_div] using H)

theorem bin_size_limit {K v c g : ℝ} {J : ℝ→ℝ}
    (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hd : 1≤d)
    (hA : AKOpen μ c) (hV : VergesData μ g J) (hU : UniformBasic U)
    (hPair : PairData μ U) {a : ℝ} (ha : a∈Ioo 0 c) :
    SizeLimit (fun n k => binMaxP U n k a) (fun n : ℕ => (n:ℝ)) (1/rate J a) := by
  have hr : 0<rate J a := mul_pos ha.1 ((rateData μ hA hV).above _ (one_div_lt_one_div_of_lt ha.1 ha.2))
  apply floor_to_ceil_cuts (tendsto_natCast_atTop_atTop (R:=ℝ)) (one_div_pos.mpr hr)
  · intro n k
    letI : IsProbabilityMeasure (U n (rootSide d n)) := hU.prob _ _
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  · intro n k l h
    letI : IsProbabilityMeasure (U n (rootSide d n)) := hU.prob _ _
    exact max_mono_count (U n (rootSide d n)) _ _ h
  · intro n
    letI : IsProbabilityMeasure (U n (rootSide d n)) := hU.prob _ _
    simp [binMaxP,maxevent_zero]
  · intro b hb
    have H := one_div_lt_one_div_of_lt (one_div_pos.mpr hr) hb
    exact bin_max_upper μ U hPPP hM hd hA hV hU hPair ha ((one_div_pos.mpr hr).trans hb) (by simpa [one_div] using H)
  · intro b hb
    have H := one_div_lt_one_div_of_lt hb.1 hb.2
    exact bin_max_lower μ U hPPP hM hd hA hV hU hPair ha hb.1 (by simpa [one_div] using H)
end
end AK
