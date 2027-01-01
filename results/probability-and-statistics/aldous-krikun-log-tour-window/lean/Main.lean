import Bounded
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
variable (U : ℕ→ℝ→Measure (Config d))
/-- The probability cuts are exactly the cuts of the actual finite-configuration
    minimum cost, with +∞ for an empty admissible family. -/
lemma CEvent_minCost (S : Config d) (s : ℝ) (m : ℕ) (a : ℝ) (hs : (S∩Cube d s).Finite) :
    S∈CEvent d s m (a*m) ↔ minCost (S∩Cube d s) hs m ≤ ((a*m:ℝ):WithTop ℝ) :=
  cycle_iff_minCost hs m (a*m)
/-- The existential maximum-size probability event is the exact upper cut of
    the largest size of a cheap cycle. The zero-sized cycle handles empty samples. -/
lemma MaxEvent_maxSize (S : Config d) (s a : ℝ) (k : ℕ) (hs : (S∩Cube d s).Finite) :
    S∈MaxEvent d s a k ↔ k≤maxSize (S∩Cube d s) hs a := by
  rw [MaxEvent,Set.mem_iUnion]
  exact maxSize_iff hs a k
/-- Literal Aldous--Krikun Open Problem 5 (published p.92): the stronger
    all-polylog growth condition implies the superlog condition proved here. -/
theorem aldous_krikun_open_problem5 {K v c g : ℝ} {J : ℝ→ℝ} (hd : 2≤d)
    (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hA : AKOpen μ c) (hV : VergesData μ g J)
    (hU : UniformBasic U) (hPair : PairData μ U) (hS : SelectionData μ U)
    {cf : ℝ→ℝ} (hF : AKFraction U c cf) {m : ℕ→ℕ}
    (hv : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 0))
    (hpoly : ∀ α : ℝ, Tendsto (fun n => (m n:ℝ)/(Real.log n)^α) atTop atTop) :
    BinTourLimit U m c := by
  have h0 : Tendsto (fun n => (m n:ℝ)) atTop atTop := by simpa using hpoly 0
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [h0.eventually (eventually_ge_atTop (j:ℝ))] with n hn
    exact_mod_cast hn
  have h1 : Tendsto (fun n => (m n:ℝ)/Real.log n) atTop atTop := by simpa using hpoly 1
  exact bin_infty μ U hPPP hM (by omega) hA hV hU hPair hS hF hm hv h1
/-- The window value is defined for all positive real q, not only along a
    given sequence; the root is unique and has the claimed small-q limit. -/
theorem window_function {K v c g : ℝ} {J : ℝ→ℝ} (hd : 2≤d)
    (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hA : AKOpen μ c)
    (hV : VergesData μ g J) :
    ∃ r : ℝ→ℝ, (∀ q>0,r q∈Ioo 0 c ∧ rate J (r q)=1/q) ∧
      Tendsto (fun q => q*Real.log (r q)) (𝓝[>] (0:ℝ)) (𝓝 (-1/(d:ℝ))) := by
  classical
  have H (q : ℝ) : ∃ a : ℝ, 0<q → a∈Ioo 0 c ∧ rate J a=1/q := by
    by_cases h : 0<q
    · obtain ⟨a,ha,_⟩ := rate_root μ hPPP hM (by omega) hA hV h
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun hq => (h hq).elim⟩
  choose r hr using H
  exact ⟨r,hr,window_root_log μ hPPP hM (by omega) hA hV r hr⟩

/-- Both models have the unique critical-window limit specified by the same
    rate equation. The sublogarithmic and superlogarithmic cuts are given by
    poisson_zero/infty and bin_zero/infty. -/
theorem common_window {K v c g : ℝ} {J : ℝ→ℝ} (hd : 2≤d)
    (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hA : AKOpen μ c) (hV : VergesData μ g J)
    (hU : UniformBasic U) (hPair : PairData μ U)
    {side : ℕ→ℝ} {m l : ℕ→ℕ} (hside : Tendsto side atTop atTop)
    (hm : Tendsto m atTop atTop) (hl : Tendsto l atTop atTop) {q : ℝ} (hq : 0<q)
    (hP : Tendsto (fun n => (m n:ℝ)/Real.log (Vol d side n)) atTop (𝓝 q))
    (hB : Tendsto (fun n => (l n:ℝ)/Real.log n) atTop (𝓝 q)) :
    ∃! a, a∈Ioo 0 c ∧ rate J a=1/q ∧ TourLimit μ side m a ∧ BinTourLimit U l a := by
  obtain ⟨a,⟨ha,he⟩,hu⟩ := rate_root μ hPPP hM (by omega) hA hV hq
  exact ⟨a,⟨ha,he,poisson_finite μ hPPP hM (by omega) hA hV hside hm hq ha he hP,
    bin_finite μ U hPPP hM (by omega) hA hV hU hPair hl hq ha he hB⟩,fun b hb => hu b ⟨hb.1,hb.2.1⟩⟩
end
end AK
#print axioms AK.route_sublist
#print axioms AK.cycle_shortcut
#print axioms AK.anchor_local
#print axioms AK.cover_grid
#print axioms AK.pack_grid
#print axioms AK.upper_grid
#print axioms AK.lower_grid
#print axioms AK.p_lower_small
#print axioms AK.identify_g
#print axioms AK.ldp_p
#print axioms AK.rate_envelopes
#print axioms AK.rate_root
#print axioms AK.window_root_log
#print axioms AK.poisson_zero
#print axioms AK.poisson_finite
#print axioms AK.poisson_infty
#print axioms AK.max_upper
#print axioms AK.max_lower
#print axioms AK.scale_forward
#print axioms AK.selection_lower
#print axioms AK.superlog_high
#print axioms AK.bin_lim_from_poisson
#print axioms AK.bin_zero
#print axioms AK.bin_finite
#print axioms AK.bin_infty
#print axioms AK.bin_max_upper
#print axioms AK.bin_max_lower
#print axioms AK.CEvent_minCost
#print axioms AK.MaxEvent_maxSize
#print axioms AK.aldous_krikun_open_problem5
#print axioms AK.average_cut
#print axioms AK.max_ratio_cut
#print axioms AK.floor_to_ceil_cuts
#print axioms AK.poisson_size_limit
#print axioms AK.bin_size_limit
#print axioms AK.window_function
#print axioms AK.common_window
#print axioms AK.poisson_bounded_high
#print axioms AK.poisson_bounded_no_limit
#print axioms AK.bin_bounded_no_limit
