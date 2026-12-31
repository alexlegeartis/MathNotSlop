import Convexity

namespace ST
open Set Filter
open scoped Topology
noncomputable section

-- Elementary sign lemma independently suggested by collaborator I.
/-- Convexity alone suffices once a later value is negative.
Apply also with x ↦ -x on the reflected ray for the right threshold. -/
theorem sign_split {f : ℝ → ℝ} {D : Set ℝ} (hf : ConvexOn ℝ D f)
    {z b : ℝ} (hz : z ∈ D) (hb : b ∈ D) (h : z < b) (fz : f z = 0)
    (fb : f b < 0) {x : ℝ} (hx : x ∈ D) (xb : x ≤ b) :
    (x < z → 0 < f x) ∧ (z < x → f x < 0) := by
  have interp : ∀ u v : ℝ, u ∈ D → u < v → v ≤ b → f u ≤ 0 → f v < 0 := by
    intro u v hu uv vb fu
    have pos := uv.trans_le vb
    let a := (b-v)/(b-u)
    let c := (v-u)/(b-u)
    have dp := sub_pos.mpr pos
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr vb) dp.le
    have hc : 0 < c := div_pos (sub_pos.mpr uv) dp
    have he : a+c=1 := by unfold a c; field_simp; ring
    have hm := hf.2 hu hb ha hc.le he
    simp only [smul_eq_mul] at hm
    have eq : a*u+c*b=v := by unfold a c; field_simp; ring
    rw [eq] at hm
    exact hm.trans_lt (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha fu)
      (mul_neg_of_pos_of_neg hc fb))
  exact ⟨fun xz => lt_of_not_ge (fun H => (interp x z hx xz h.le H).ne fz),
    fun zx => interp z x hz zx xb fz.le⟩

theorem left_cont : ContinuousOn leftRatio U := by
  unfold leftRatio
  have hΓ : ContinuousOn (fun μ : ℝ=>Real.Gamma (1+μ)) U :=
    gamma_cont.comp (continuousOn_const.add continuousOn_id) (fun μ hμ=>by change 0<μ at hμ; exact show 0<1+μ by linarith)
  have hz : ContinuousOn (fun μ : ℝ=>zeta (1+2*μ)) U :=
    zeta_cont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun μ hμ=>by change 0<μ at hμ; exact show 1<1+2*μ by linarith)
  have hz3 := zeta_pos (s:=3) (by norm_num)
  have hc : 0<2*zeta 3 := by positivity
  have hd : ContinuousOn (fun μ : ℝ=>(2*zeta 3)^μ) U :=
    (continuous_const.rpow continuous_id (fun _=>Or.inl hc.ne')).continuousOn
  exact ((hΓ.pow 2).mul hz).div hd (fun _ _ => (Real.rpow_pos_of_pos hc _).ne')

theorem Llog_cont : ContinuousOn Llog U :=
  left_cont.log (fun μ hμ => (left_pos hμ).ne')

theorem left_at_zero : Tendsto leftRatio (𝓝[>]0) atTop := by
  have hzArg : Tendsto (fun μ : ℝ => 1+2*μ) (𝓝[>]0) (𝓝[>]1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Continuous (fun μ : ℝ=>1+2*μ) := by fun_prop
      simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      change 0<μ at hμ
      exact show 1<1+2*μ by linarith
  have hz := zeta_at_one.comp hzArg
  have hΓ : ContinuousAt (fun μ : ℝ=>Real.Gamma (1+μ)) 0 := by
    have h : ContinuousAt Real.Gamma (1:ℝ) := gamma_cont.continuousAt (Ioi_mem_nhds (by norm_num))
    have hc : Continuous (fun μ : ℝ=>1+μ) := by fun_prop
    have h' : ContinuousAt Real.Gamma ((fun μ : ℝ=>1+μ) 0) := by simpa using h
    exact h'.comp (hc.continuousAt (x:=0))
  have hΓlim : Tendsto (fun μ : ℝ=>Real.Gamma (1+μ)) (𝓝[>]0) (𝓝 1) := by
    simpa [Real.Gamma_one] using hΓ.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hΓ2 := hΓlim.pow 2
  have hc : 0<2*zeta 3 := mul_pos (by norm_num) (zeta_pos (by norm_num))
  have hd : Tendsto (fun μ : ℝ=>(2*zeta 3)^μ) (𝓝[>]0) (𝓝 1) := by
    have h : Continuous (fun μ : ℝ=>(2*zeta 3)^μ) :=
      continuous_const.rpow continuous_id (fun _=>Or.inl hc.ne')
    simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hh : Tendsto (fun μ : ℝ=>(Real.Gamma (1+μ))^2/(2*zeta 3)^μ) (𝓝[>]0) (𝓝 1) := by
    have hh := hΓ2.div hd one_ne_zero
    change Tendsto (fun μ : ℝ => (Real.Gamma (1+μ))^2/(2*zeta 3)^μ) (𝓝[>]0) (𝓝 ((1:ℝ)^2/1)) at hh
    simpa using hh
  have ht := hh.pos_mul_atTop (by norm_num : (0:ℝ)<1) hz
  apply ht.congr'
  exact Eventually.of_forall (fun μ=>by unfold leftRatio; dsimp [Function.comp_def]; ring)

theorem Llog_one : Llog 1<0 := by
  unfold Llog
  rw [left_one]
  exact Real.log_neg (by norm_num) (by norm_num)

theorem cutoff_exists : ∃ μ₀∈Ioo (0:ℝ) 1, Llog μ₀=0 := by
  have he := left_at_zero.eventually (eventually_gt_atTop 1)
  have hi : ∀ᶠ μ : ℝ in 𝓝[>]0, μ∈Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with μ h0 h1
    exact ⟨h0,h1⟩
  obtain ⟨a,ha,ha'⟩ := (hi.and he).exists
  have hpos : 0<Llog a := Real.log_pos ha'
  have hsubset : Icc a 1 ⊆ U := fun t ht=>ha.1.trans_le ht.1
  obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' ha.2.le (Llog_cont.mono hsubset)
    (show (0:ℝ)∈Icc (Llog 1) (Llog a) from ⟨Llog_one.le,hpos.le⟩)
  have hz1 : z<1 := by by_contra! h; have h' : z=1 := le_antisymm hz.2 h; rw [h'] at hz0; linarith [Llog_one]
  exact ⟨z,⟨hsubset hz,hz1⟩,hz0⟩

theorem cutoff_sign {z : ℝ} (hz : z∈Ioo (0:ℝ) 1) (hz0 : Llog z=0)
    {μ : ℝ} (hμ : 0<μ) (hμ1 : μ≤1) :
    (μ<z → 1<leftRatio μ) ∧ (z<μ → leftRatio μ<1) := by
  have hh := sign_split Llog_convex (z:=z) (b:=1) hz.1 (by norm_num [U]) hz.2 hz0 Llog_one hμ hμ1
  have hp := left_pos hμ
  constructor
  · intro hm
    exact (Real.log_lt_log_iff (by norm_num) hp).1 (by simpa [Llog] using hh.1 hm)
  · intro hm
    exact (Real.log_lt_log_iff hp (by norm_num)).1 (by simpa [Llog] using hh.2 hm)

theorem root_equiv {μ : ℝ} (hμ : 0<μ) :
    Llog μ=0 ↔ (Real.Gamma (1+μ))^2*zeta (1+2*μ)=(2*zeta 3)^μ := by
  have hpos := left_pos hμ
  have hp : 0<(2*zeta 3)^μ := Real.rpow_pos_of_pos (mul_pos (by norm_num) (zeta_pos (by norm_num))) _
  unfold Llog
  have he : Real.log (leftRatio μ)=0 ↔ leftRatio μ=1 := by
    constructor
    · intro h; exact Real.log_injOn_pos hpos (by norm_num) (by simpa using h)
    · intro h; simp [h]
  rw [he]
  unfold leftRatio
  rw [div_eq_iff hp.ne',one_mul]

theorem cutoff_unique : ∃! μ₀ : ℝ, μ₀∈Ioo (0:ℝ) 1 ∧
    (Real.Gamma (1+μ₀))^2*zeta (1+2*μ₀)=(2*zeta 3)^μ₀ := by
  obtain ⟨z,hz,hz0⟩ := cutoff_exists
  refine ⟨z,⟨hz,(root_equiv hz.1).1 hz0⟩,?_⟩
  intro t ht
  have ht0 := (root_equiv ht.1.1).2 ht.2
  have hs := cutoff_sign hz hz0 ht.1.1 ht.1.2.le
  rcases lt_trichotomy t z with h|rfl|h
  · have hh := hs.1 h
    have e : leftRatio t=1 := Real.log_injOn_pos (left_pos ht.1.1) (by norm_num)
      (by simpa [Llog] using ht0)
    linarith
  · rfl
  · have hh := hs.2 h
    have e : leftRatio t=1 := Real.log_injOn_pos (left_pos ht.1.1) (by norm_num)
      (by simpa [Llog] using ht0)
    linarith

theorem Rlog_one : Rlog 1<0 := by unfold Rlog; rw [right_one]; exact Real.log_neg (by norm_num) (by norm_num)
theorem Rlog_two : Rlog 2=0 := by simp [Rlog,right_two]

theorem right_sign {μ : ℝ} (hm : 1≤μ) :
    (μ<2 → rightRatio μ<1) ∧ (2<μ → 1<rightRatio μ) := by
  have hp : 0<μ := by linarith
  have h1 : 1∈U := by norm_num [U]
  have h2 : 2∈U := by norm_num [U]
  have hn := Rlog_one
  have hz := Rlog_two
  constructor
  · intro hμ
    rcases eq_or_lt_of_le hm with rfl|h
    · rw [right_one]; norm_num
    · have hh := Rlog_convex.secant_mono_aux1 h1 h2 h hμ
      rw [hz] at hh
      have hneg : Rlog μ<0 := by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hμ) hn]
      exact (Real.log_lt_log_iff (right_pos hp) (by norm_num)).1 (by simpa [Rlog] using hneg)
  · intro hμ
    have hh := Rlog_convex.slope_mono_adjacent h1 hp (by norm_num : (1:ℝ)<2) hμ
    rw [hz] at hh
    have hh' := (div_le_div_iff₀ (by norm_num : (0:ℝ)<2-1) (sub_pos.mpr hμ)).mp hh
    have hpos : 0<Rlog μ := by nlinarith
    exact (Real.log_lt_log_iff (by norm_num) (right_pos hp)).1 (by simpa [Rlog] using hpos)

end
end ST
