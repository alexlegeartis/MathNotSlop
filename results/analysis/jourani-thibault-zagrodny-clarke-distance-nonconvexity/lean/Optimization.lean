import WeakRecovery

noncomputable section
namespace JTZ
open Set Filter Metric
open scoped Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Data
variable (d : Data H)

def val (p : H) : ℝ := sSup (d.obj p '' d.K)
def srcObj (p z : H) : ℝ := ⟪p,z⟫-q z
def srcVal (p : H) : ℝ := sSup (srcObj p '' d.S)

theorem obj_bdd (p : H) : BddAbove (d.obj p '' d.K) := by
  refine ⟨‖p‖*(1+1/d.c),?_⟩
  rintro a ⟨z,hz,rfl⟩
  have H := real_inner_le_norm p z
  have HB := mul_le_mul_of_nonneg_left (d.norm_bound_K hz) (norm_nonneg p)
  unfold obj F
  linarith [d.B_nonneg z,one_div_pos.mpr d.Mpos]

theorem srcObj_bdd (p : H) : BddAbove (srcObj p '' d.S) := by
  refine ⟨‖p‖*(1+1/d.c),?_⟩
  rintro a ⟨z,hz,rfl⟩
  have H := real_inner_le_norm p z
  have HB := mul_le_mul_of_nonneg_left (d.norm_bound_K (d.S_subset_K hz)) (norm_nonneg p)
  unfold srcObj q
  linarith [sq_nonneg ‖z‖]

theorem obj_image_nonempty (p : H) : (d.obj p '' d.K).Nonempty :=
  ⟨d.obj p 0,⟨0,d.zero_mem_K,rfl⟩⟩

theorem srcObj_image_nonempty (p : H) : (srcObj p '' d.S).Nonempty :=
  d.nonempty_S.image _

theorem obj_le_val (p : H) {z : H} (hz : z∈d.K) : d.obj p z≤d.val p :=
  le_csSup (d.obj_bdd p) ⟨z,hz,rfl⟩

theorem srcObj_le_srcVal (p : H) {z : H} (hz : z∈d.S) : srcObj p z≤d.srcVal p :=
  le_csSup (d.srcObj_bdd p) ⟨z,hz,rfl⟩

/-- Weak upper semicontinuity of the objective from positivity of B
and weak convergence of the linear term. -/
theorem obj_weak_upper (p : H) {u : ℕ→H} {z : H} (hw : WeakTends u z)
    (ε : ℝ) (he : 0<ε) : ∀ᶠ n in atTop, d.obj p (u n) ≤ d.obj p z+ε := by
  have ht := (tendsto_order.1 (hw p)).2 (⟪p,z⟫+ε/2) (by linarith)
  have hq := weak_quad_lower d.B d.B_symm d.B_nonneg hw (ε/2) (by linarith)
  filter_upwards [ht,hq] with n hn hqn
  unfold obj F
  linarith

/-- Existence of an actual maximizer on K, using a bounded approximate
maximizing sequence and the general weak subsequence theorem. -/
theorem max_exists (wc : WeakCompactness H) (p : H) : ∃ z, d.MaxAt p z := by
  have hApprox (n : ℕ) : ∃ z∈d.K, d.val p-1/((n:ℝ)+1)<d.obj p z := by
    have hp : (0:ℝ)<1/((n:ℝ)+1) := by positivity
    have hlt : d.val p-1/((n:ℝ)+1)<d.val p := sub_lt_self _ hp
    obtain ⟨a,ha,ha'⟩ := exists_lt_of_lt_csSup (d.obj_image_nonempty p) hlt
    obtain ⟨z,hz,rfl⟩ := ha
    exact ⟨z,hz,ha'⟩
  choose z hz hApprox using hApprox
  have hC : ∀ n, ‖z n‖≤1+1/d.c := fun n => d.norm_bound_K (hz n)
  obtain ⟨φ,w,hφ,hw⟩ := wc z (1+1/d.c) hC
  have hwK : w∈d.K := weak_quad_closed_le d.A d.symm d.Qnonneg hw (fun n => hz (φ n))
  have hlim0 : Tendsto (fun n : ℕ => d.val p-1/((n:ℝ)+1)) atTop (𝓝 (d.val p)) := by
    simpa using (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)))
  have hlim : Tendsto (fun n => d.obj p (z n)) atTop (𝓝 (d.val p)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim0 tendsto_const_nhds
      (fun n=>(hApprox n).le) (fun n=>d.obj_le_val p (hz n))
  have hlim' := hlim.comp hφ.tendsto_atTop
  have hval : d.val p≤d.obj p w := by
    by_contra! h
    let e := (d.val p-d.obj p w)/3
    have he : 0<e := by dsimp [e]; linarith
    have hl := (tendsto_order.1 hlim').1 (d.val p-e) (by linarith)
    have hu := d.obj_weak_upper p hw e he
    obtain ⟨n,hnl,hnu⟩ := (hl.and hu).exists
    dsimp [Function.comp,e] at *
    linarith
  exact ⟨w,hwK,fun v hv => (d.obj_le_val p hv).trans hval⟩

def optim (wc : WeakCompactness H) (p : H) : H :=
  Classical.choose (d.max_exists wc p)

theorem optim_spec (wc : WeakCompactness H) (p : H) : d.MaxAt p (d.optim wc p) :=
  Classical.choose_spec (d.max_exists wc p)

theorem val_eq_obj {p z : H} (hz : d.MaxAt p z) : d.val p=d.obj p z := by
  apply le_antisymm
  · apply csSup_le (d.obj_image_nonempty p)
    rintro a ⟨w,hw,rfl⟩
    exact hz.2 w hw
  · exact d.obj_le_val p hz.1

theorem obj_mix (p z w : H) (t : ℝ) :
    d.obj p ((1-t) • z+t • w)=(1-t)*d.obj p z+t*d.obj p w+
      t*(1-t)*quad d.B (z-w) := by
  unfold obj F
  rw [quad_mix d.B d.B_symm]
  simp only [inner_add_right,real_inner_smul_right]
  ring

/-- The gap controls the B-quadratic form. Use feasible convex mixtures
and let the step tend to zero; no quantitative spectral lower gap assumed. -/
theorem max_gap {p z w : H} (hz : d.MaxAt p z) (hw : w∈d.K) :
    quad d.B (z-w) ≤ d.obj p z-d.obj p w := by
  let t : ℕ→ℝ := fun n => 1/((n:ℝ)+1)
  have ht0 : ∀ n,0<t n := fun n => by dsimp [t]; positivity
  have ht1 : ∀ n,t n≤1 := fun n => by
    dsimp [t]
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg n (α:=ℝ)]
  have hineq : ∀ n,(1-t n)*quad d.B (z-w) ≤ d.obj p z-d.obj p w := by
    intro n
    have hm : (1-t n) • z+t n • w∈d.K :=
      d.convex_K hz.1 hw (sub_nonneg.mpr (ht1 n)) (ht0 n).le (by ring)
    have H := hz.2 _ hm
    rw [d.obj_mix] at H
    apply (le_of_mul_le_mul_left ?_ (ht0 n))
    nlinarith
  have hlim : Tendsto (fun n => (1-t n)*quad d.B (z-w)) atTop (𝓝 (quad d.B (z-w))) := by
    have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (h1.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))).mul_const (quad d.B (z-w))
    simpa [t] using h
  exact le_of_tendsto' hlim hineq

theorem max_unique (hne : d.NoTopEigen) {p z w : H}
    (hz : d.MaxAt p z) (hw : d.MaxAt p w) : z=w := by
  have h1 := d.max_gap hz hw.1
  have h2 := hw.2 z hz.1
  by_contra hne'
  have H := d.B_pos hne (sub_ne_zero.mpr hne')
  linarith

theorem val_optim (wc : WeakCompactness H) (p : H) :
    d.val p=d.obj p (d.optim wc p) := d.val_eq_obj (d.optim_spec wc p)

/-- Conjugate equality at every p, not just p=2x. The restricted-domain
suprema are the conjugates of q+I_S and F+I_K, respectively. -/
theorem conjugates_equal (wc : WeakCompactness H) (hne : d.NoTopEigen) (p : H) :
    d.srcVal p=d.val p := by
  apply le_antisymm
  · apply csSup_le (d.srcObj_image_nonempty p)
    rintro a ⟨z,hz,rfl⟩
    have H := d.obj_le_val p (d.S_subset_K hz)
    simpa [obj,srcObj,d.F_on_S hz] using H
  · rw [d.val_optim wc p]
    obtain ⟨s,hs,hw,hq⟩ := d.recovery_sequence wc hne (d.optim_spec wc p).1
    have H : Tendsto (fun n=>srcObj p (s n)) atTop
        (𝓝 (d.obj p (d.optim wc p))) := (hw p).sub hq
    exact le_of_tendsto' H (fun n => d.srcObj_le_srcVal p (hs n))

/-- The pointwise convex supremum is Lipschitz on the full Hilbert space. -/
theorem val_diff_bounds (wc : WeakCompactness H) (p r : H) :
    ⟪r-p,d.optim wc p⟫ ≤ d.val r-d.val p ∧
      d.val r-d.val p≤⟪r-p,d.optim wc r⟫ := by
  have h1 := d.obj_le_val r (d.optim_spec wc p).1
  have h2 := d.obj_le_val p (d.optim_spec wc r).1
  rw [d.val_optim wc p] at h2
  rw [d.val_optim wc r] at h1
  -- Express both values by the maximizing objectives.
  rw [d.val_optim wc r,d.val_optim wc p]
  unfold obj at *
  simp only [inner_sub_left]
  constructor <;> linarith

theorem val_lipschitz (wc : WeakCompactness H) (p r : H) :
    |d.val r-d.val p| ≤ (1+1/d.c)*‖r-p‖ := by
  have hb := d.val_diff_bounds wc p r
  have h1 := abs_real_inner_le_norm (r-p) (d.optim wc p)
  have h2 := abs_real_inner_le_norm (r-p) (d.optim wc r)
  have h3 := mul_le_mul_of_nonneg_left (d.norm_bound_K (d.optim_spec wc p).1) (norm_nonneg (r-p))
  have h4 := mul_le_mul_of_nonneg_left (d.norm_bound_K (d.optim_spec wc r).1) (norm_nonneg (r-p))
  rw [abs_le]
  constructor
  · have := neg_abs_le ⟪r-p,d.optim wc p⟫
    linarith [hb.1]
  · have := le_abs_self ⟪r-p,d.optim wc r⟫
    linarith [hb.2]

/-- Every weak optimizer limit is the unique optimizer: the gap and
boundedness give B-quadratic convergence, then weak nullity. -/
theorem optim_weak_tends (wc : WeakCompactness H) (hne : d.NoTopEigen)
    {p : H} {ps : ℕ→H} (hp : Tendsto ps atTop (𝓝 p)) :
    WeakTends (fun n => d.optim wc (ps n)) (d.optim wc p) := by
  let z := d.optim wc p
  let zs : ℕ→H := fun n=>d.optim wc (ps n)
  let u : ℕ→H := fun n=>z-zs n
  let C := 1+1/d.c
  have hz : d.MaxAt p z := d.optim_spec wc p
  have hzs : ∀ n,d.MaxAt (ps n) (zs n) := fun n=>d.optim_spec wc (ps n)
  have hbd : ∀ n, ‖u n‖≤2*C := by
    intro n
    exact (norm_sub_le _ _).trans (by have h1 := d.norm_bound_K hz.1; have h2 := d.norm_bound_K (hzs n).1; dsimp [C]; linarith)
  have hgap : ∀ n,quad d.B (u n) ≤ ‖p-ps n‖*(2*C) := by
    intro n
    have h1 := d.max_gap hz (hzs n).1
    have h2 := (hzs n).2 z hz.1
    have hin : d.obj p z-d.obj p (zs n)≤⟪p-ps n,z-zs n⟫ := by
      unfold obj at *
      simp only [inner_sub_left,inner_sub_right]
      linarith
    have h3 := real_inner_le_norm (p-ps n) (u n)
    exact h1.trans (hin.trans (h3.trans (mul_le_mul_of_nonneg_left (hbd n) (norm_nonneg _))))
  have hlim : Tendsto (fun n=>‖p-ps n‖*(2*C)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
    have hn := (hc.sub hp).norm.mul_const (2*C)
    simpa using hn
  have hQ : Tendsto (fun n=>quad d.B (u n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n=>d.B_nonneg (u n)) hgap
  have hWeak := weak_null_of_quad wc d.B d.B_symm d.B_nonneg
    (fun x hx=>hne x ((d.B_zero_iff x).mp hx)) hbd hQ
  intro v
  have hc : Tendsto (fun _ : ℕ => ⟪v,z⟫) atTop (𝓝 ⟪v,z⟫) := tendsto_const_nhds
  have H := hc.sub (hWeak v)
  simpa [u,zs,z,inner_sub_right] using H

end Data
#print axioms Data.max_exists
#print axioms Data.max_gap
#print axioms Data.max_unique
#print axioms Data.conjugates_equal
#print axioms Data.val_lipschitz
#print axioms Data.optim_weak_tends
end JTZ
