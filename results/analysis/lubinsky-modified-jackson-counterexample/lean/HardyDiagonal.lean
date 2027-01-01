import HardyApprox
open scoped ENNReal Topology
open Filter Set MeasureTheory
namespace Jackson
noncomputable section

def available (d : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun k => d k≤n)
def index (d : ℕ → ℕ) (n : ℕ) : ℕ := (available d n).sup id

theorem index_mono (d : ℕ → ℕ) : Monotone (index d) := by
  intro n m hnm
  apply Finset.sup_mono
  intro k hk
  simp [available] at hk ⊢
  omega

theorem index_degree {d : ℕ → ℕ} {n : ℕ} (h : 0< index d n) :
    d (index d n)≤n := by
  have he : (available d n).Nonempty := by
    by_contra! hne
    simp [index,hne] at h
  have hh := Finset.sup_mem_of_nonempty (f:=id) he
  change index d n ∈ id '' (↑(available d n) : Set ℕ) at hh
  have hm : index d n ∈ available d n := by simpa using hh
  exact (Finset.mem_filter.mp hm).2

theorem index_tendsto (d : ℕ → ℕ) : Tendsto (index d) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (max k (d k))] with n hn
  apply Finset.le_sup (f:=id)
  simp [available]
  omega

def xi (d : ℕ → ℕ) (n : ℕ) : ℝ := (index d n : ℝ)+1-((n:ℝ)+2)⁻¹
def eta (d : ℕ → ℕ) (C : ℝ) (n : ℕ) : ℝ := (2*max 1 C) * ((index d n:ℝ)+1)⁻¹

theorem xi_pos (d : ℕ → ℕ) (n : ℕ) : 0<xi d n := by
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hk : (0:ℝ)≤ index d n := Nat.cast_nonneg _
  have h : ((n:ℝ)+2)⁻¹<1 := (inv_lt_one₀ (by positivity)).2 (by linarith)
  unfold xi
  linarith

theorem xi_mono (d : ℕ → ℕ) : StrictMono (xi d) := by
  intro n m h
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hm : (0:ℝ)≤m := Nat.cast_nonneg _
  have hnm : (n:ℝ)<m := by exact_mod_cast h
  have hk : (index d n:ℝ)≤ index d m := by exact_mod_cast (index_mono d h.le)
  have hi : ((m:ℝ)+2)⁻¹<((n:ℝ)+2)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
  unfold xi
  linarith

theorem xi_tendsto (d : ℕ → ℕ) : Tendsto (xi d) atTop atTop := by
  have htt : Tendsto (fun n => (index d n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (index_tendsto d)
  apply tendsto_atTop_mono _ htt
  intro n
  have h : ((n:ℝ)+2)⁻¹≤1 := (inv_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold xi
  linarith

theorem eta_pos (d : ℕ → ℕ) (C : ℝ) (n : ℕ) : 0<eta d C n := by
  have h : 0<max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  unfold eta
  positivity

theorem eta_tendsto (d : ℕ → ℕ) (C : ℝ) : Tendsto (eta d C) atTop (𝓝 0) := by
  have htt : Tendsto (fun n => (index d n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (index_tendsto d)
  have h1 : Tendsto (fun n => (index d n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) htt
  have hi : Tendsto (fun n => ((index d n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h1
  unfold eta
  simpa using hi.const_mul (2*max 1 C)

theorem eta_bound {d : ℕ → ℕ} {C : ℝ} {n : ℕ} (hn : 0< index d n) :
    ((index d n:ℝ))⁻¹≤eta d C n := by
  have hk : (1:ℝ)≤ index d n := by exact_mod_cast hn
  have hmax : (1:ℝ)≤max 1 C := le_max_left .. 
  have hp : (0:ℝ)< index d n := by linarith
  unfold eta
  rw [← div_eq_mul_inv,← one_div]
  apply (div_le_div_iff₀ hp (by positivity)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hmax) (show (0:ℝ)≤ index d n by positivity)]

theorem tail_mono_radius {p : ℝ≥0∞} {W f : ℝ → ℝ} (hf : MemLp (wn W f) p volume)
    {r R : ℝ} (hr : r≤R) :
    ptail p W f R≤ptail p W f r := by
  unfold ptail pn
  exact ENNReal.toReal_mono (hf.restrict (ptailset r)).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (fun x hx => hr.trans hx)))

/-- In fact the estimate holds with a strictly increasing positive radius sequence. -/
theorem modified_jackson (rellich : CompactCutoffInput)
    {p : ℝ≥0∞} (hp : 1≤p) {W : ℝ → ℝ} (hWc : Continuous W)
    (hWp : ∀ x, 0<W x) (hWm : MemLp W p volume)
    {C : ℝ} (hC : 0≤C) (hH : Hardy p W C) (hD : CompactDensity p W) :
    ∃ η ξ : ℕ → ℝ,
      (∀ n, 0<η n ∧ 0<ξ n) ∧ StrictMono ξ ∧
      Tendsto η atTop (𝓝 0) ∧ Tendsto ξ atTop atTop ∧
      ∀ n f, LocAC f → MemLp (wn W (deriv f)) p volume →
        ∃ P : Polynomial ℝ, P.natDegree≤n ∧
        MemLp (wn W (fun x => f x-P.eval x)) p volume ∧
        pw p W (fun x => f x-P.eval x) ≤ η n*pw p W (deriv f)+ptail p W f (ξ n) := by
  classical
  have hA : ∀ k : ℕ, ∃ d : ℕ, ∀ f : ℝ → ℝ, LocAC f →
      MemLp (wn W (deriv f)) p volume → ∃ P : Polynomial ℝ, P.natDegree≤d ∧
      MemLp (wn W (fun x => f x-P.eval x)) p volume ∧
      pw p W (fun x => f x-P.eval x) ≤ ((max k 1 : ℕ):ℝ)⁻¹*pw p W (deriv f)+ptail p W f ((k:ℝ)+1) := by
    intro k
    have hh : (1:ℝ)≤(max k 1 : ℕ) := by exact_mod_cast (le_max_right k 1)
    exact generalized_approx rellich hp hWc hWp hWm hC hH hD _ _ (by positivity)
  choose d hd using hA
  refine ⟨eta d C,xi d,fun n => ⟨eta_pos ..,xi_pos ..⟩,xi_mono d,eta_tendsto ..,xi_tendsto d,?_⟩
  intro n f hfa hfm
  obtain ⟨hHm,hh⟩ := hH f hfa hfm
  have hf := weighted_mem p hWm hHm
  let k := index d n
  by_cases hk : k=0
  · have hη : C≤eta d C n := by
      unfold eta
      change index d n=0 at hk
      rw [hk]
      simp only [Nat.cast_zero,zero_add,inv_one,mul_one]
      linarith [le_max_right (1:ℝ) C,le_max_left (1:ℝ) C]
    refine ⟨Polynomial.C (f 0),by simp,by simpa only [Polynomial.eval_C] using hHm,?_⟩
    simp only [Polynomial.eval_C]
    exact hh.trans (le_trans (mul_le_mul_of_nonneg_right hη (pn_nonneg ..))
      (le_add_of_nonneg_right (pn_nonneg ..)))
  · have hkp : 0<k := Nat.pos_of_ne_zero hk
    obtain ⟨P,hPd,hPm,hP⟩ := hd k f hfa hfm
    have hmax : max k 1=k := max_eq_left hkp
    rw [hmax] at hP
    have hr : xi d n≤(k:ℝ)+1 := by
      unfold xi k
      exact sub_le_self _ (by positivity)
    have ht := tail_mono_radius hf hr
    refine ⟨P,hPd.trans (index_degree hkp),hPm,hP.trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (eta_bound hkp) (pn_nonneg ..)) ht

end
end Jackson
