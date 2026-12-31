import Core
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace Essen

lemma disk_norm {z:ℂ} (hz:z∈disk) : ‖z‖<1 := by
  simpa [disk,Metric.mem_ball,dist_zero_right] using hz
lemma disk_one_ne {z:ℂ} (hz:z∈disk) : 1-z≠0 := by
  intro he
  have h:z=1:= (sub_eq_zero.mp he).symm
  simpa [h] using disk_norm hz

lemma cayley_re {z:ℂ} (hz:1-z≠0) :
    (cayley z).re=(1-‖z‖^2)/‖1-z‖^2 := by
  unfold cayley
  rw [Complex.div_re,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,zero_add,zero_sub,Complex.normSq_apply]
  have hnorm:0<Complex.normSq (1-z):=Complex.normSq_pos.mpr hz
  have hd:0<(1-z.re)*(1-z.re)+(-z.im)*(-z.im):=by
    simpa [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] using hnorm
  field_simp [hd.ne'] <;> ring

lemma cayley_half {z:ℂ} (hz:z∈disk) : cayley z∈half := by
  change 0<(cayley z).re
  rw [cayley_re (disk_one_ne hz)]
  have h:=disk_norm hz
  exact div_pos (by nlinarith [norm_nonneg z]) (by positivity [norm_pos_iff.mpr (disk_one_ne hz)])

lemma plus_one_ne {w:ℂ} (hw:w∈half) : w+1≠0 := by
  intro he
  have hr:0<w.re:=hw
  have hh:=congrArg Complex.re he
  simp at hh; linarith

lemma inverse_disk {w:ℂ} (hw:w∈half) : inverseCayley w∈disk := by
  have hr:0<w.re:=hw
  have hs:‖w-1‖^2<‖w+1‖^2:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,add_zero,sub_zero]
    nlinarith
  have hn:‖w-1‖<‖w+1‖:=by
    by_contra! h; nlinarith [norm_nonneg (w-1),norm_nonneg (w+1)]
  rw [disk,Metric.mem_ball,dist_zero_right,inverseCayley,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (plus_one_ne hw))).mpr hn

lemma inverse_cayley {z:ℂ} (hz:z∈disk) : inverseCayley (cayley z)=z := by
  have hd:=plus_one_ne (cayley_half hz)
  unfold inverseCayley cayley at *
  field_simp [disk_one_ne hz] at hd ⊢
  <;> ring

lemma cayley_inverse {w:ℂ} (hw:w∈half) : cayley (inverseCayley w)=w := by
  have hd:=disk_one_ne (inverse_disk hw)
  unfold cayley inverseCayley at *
  field_simp [plus_one_ne hw] at hd ⊢
  <;> ring

lemma cayley_inj : Set.InjOn cayley disk := by
  intro z hz w hw he
  have hh:=congrArg inverseCayley he
  simpa [inverse_cayley hz,inverse_cayley hw] using hh

lemma cayley_surj : Set.SurjOn cayley disk half :=
  fun w hw=>⟨inverseCayley w,inverse_disk hw,cayley_inverse hw⟩

lemma cayley_hasDeriv {z:ℂ} (hz:z∈disk) :
    HasDerivAt cayley (2/(1-z)^2) z := by
  have h1:HasDerivAt (fun w:ℂ=>1+w) 1 z:=by simpa using (hasDerivAt_id z).const_add 1
  have h2:HasDerivAt (fun w:ℂ=>1-w) (-1) z:=by simpa using (hasDerivAt_id z).const_sub 1
  have hd := h1.div h2 (disk_one_ne hz)
  have he:(1*(1-z)-(1+z)*(-1))/(1-z)^2=2/(1-z)^2:=by ring
  rw [he] at hd
  exact hd

/-- Integrate the positive-real-part complex derivative along a straight
segment. This is proved by a real one-variable mean-value argument. -/
theorem G_injOn {p C:ℝ} (h:Good p C) : Set.InjOn (G p C) half := by
  intro u hu v hv he
  by_contra! hn
  let d:=v-u
  have hd:d≠0:=sub_ne_zero.mpr hn.symm
  let W:ℂ→ℂ:=fun s=>u+s*d
  let H:ℂ→ℂ:=fun s=>G p C (W s)/d
  let f:ℝ→ℝ:=fun t=>(H (t:ℂ)).re
  have hW:∀ t∈Icc (0:ℝ) 1,0<(W (t:ℂ)).re := by
    intro t ht
    have hu':0<u.re:=hu
    have hv':0<v.re:=hv
    have hre:(W (t:ℂ)).re=(1-t)*u.re+t*v.re:=by
      simp [W,d,Complex.add_re,Complex.sub_re,Complex.mul_re]
      ring
    rw [hre]
    by_cases ht0:t=0
    · simpa [ht0] using hu'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hu'.le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hv')
  have hF:∀ t∈Icc (0:ℝ) 1,HasDerivAt f (GP p C (W (t:ℂ))).re t := by
    intro t ht
    let z:ℂ:=(t:ℂ)
    have h1:HasDerivAt W d z := by
      unfold W
      simpa using ((hasDerivAt_id z).mul_const d).const_add u
    have h2:HasDerivAt H (GP p C (W z)) z := by
      have hh:= ((G_hasDeriv h (hW t ht).le).comp z h1).div_const d
      unfold H
      simpa [hd] using hh
    exact h2.real_of_complex
  have hmono:StrictMonoOn f (Icc (0:ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t ht=>(hF t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hF t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht=>GP_re_pos h (hW t (interior_subset ht)).le)
  have hlt:=hmono (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_lt_one
  have h0:f 0=(G p C u/d).re:=by simp [f,H,W]
  have h1:f 1=(G p C v/d).re := by
    have hh:W 1=v:=by dsimp [W,d]; ring
    simp [f,H,hh]
  rw [h0,h1,he] at hlt
  exact lt_irrefl _ hlt

lemma F_zero (p C:ℝ) : F p C 0=0 := by simp [F,cayley]

lemma disk_zero : (0:ℂ)∈disk := by simp [disk]

theorem F_injOn {p C:ℝ} (h:Good p C) : Set.InjOn (F p C) disk := by
  intro z hz w hw he
  unfold F at he
  have hi: I ≠0:=Complex.I_ne_zero
  apply cayley_inj hz hw
  apply G_injOn h (cayley_half hz) (cayley_half hw)
  have hm:=mul_left_cancel₀ hi he
  exact sub_left_injective hm

lemma F_hasDeriv {p C:ℝ} (h:Good p C) {z:ℂ} (hz:z∈disk) :
    HasDerivAt (F p C) (I*(GP p C (cayley z)*(2/(1-z)^2))) z := by
  have hg:= (G_hasDeriv h (show 0 ≤ (cayley z).re from (cayley_half hz).le)).comp z (cayley_hasDeriv hz)
  unfold F
  exact (hg.sub_const (G p C 1)).const_mul I

theorem F_holomorphic {p C:ℝ} (h:Good p C) : DifferentiableOn ℂ (F p C) disk :=
  fun z hz=>(F_hasDeriv h hz).differentiableAt.differentiableWithinAt

lemma F_continuousOn {p C:ℝ} (h:Good p C) : ContinuousOn (F p C) disk :=
  (F_holomorphic h).continuousOn

lemma F_deriv_ne {p C:ℝ} (h:Good p C) {z:ℂ} (hz:z∈disk) :
    deriv (F p C) z≠0 := by
  rw [(F_hasDeriv h hz).deriv]
  have hp:GP p C (cayley z)≠0:=by
    intro he
    have hh:=GP_re_pos h (show 0 ≤ (cayley z).re from (cayley_half hz).le)
    rw [he] at hh; simpa using hh
  exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero hp (div_ne_zero (by norm_num) (pow_ne_zero _ (disk_one_ne hz))))

lemma XR_mem {p C:ℝ} (h:Good p C) {R:ℝ} (hR:0<R) : XR p C R∈D p C := by
  have hhalf:(R:ℂ)∈half:=by simpa [half]
  refine ⟨inverseCayley (R:ℂ),inverse_disk hhalf,?_⟩
  simp [F,XR,cayley_inverse hhalf]

lemma D_zero (p C:ℝ) : (0:ℂ)∈D p C := ⟨0,disk_zero,F_zero _ _⟩

/-- Generic classical open mapping / holomorphic inverse and Liouville
theorems, used only to turn a verified conformal disk injection into its
proper simply connected image and conformal homeomorphism. -/
structure ConformalImage (f:ℂ→ℂ) where
  inv : ℂ→ℂ
  op : IsOpen (f '' disk)
  conn : IsConnected (f '' disk)
  proper : f '' disk≠univ
  inv_maps : Set.MapsTo inv (f '' disk) disk
  left_inv : Set.LeftInvOn inv f disk
  right_inv : Set.RightInvOn inv f (f '' disk)
  hol_inv : DifferentiableOn ℂ inv (f '' disk)

def KnownConformal : Prop :=
  ∀ f:ℂ→ℂ,DifferentiableOn ℂ f disk→Set.InjOn f disk→
    (∀ z∈disk,deriv f z≠0)→Nonempty (ConformalImage f)

theorem family_conformal (K:KnownConformal) {p C:ℝ} (h:Good p C) : Nonempty (ConformalImage (F p C)) :=
  K _ (F_holomorphic h) (F_injOn h) (fun z hz=>F_deriv_ne h hz)

#print axioms G_injOn
#print axioms F_injOn
#print axioms F_holomorphic
end Essen
