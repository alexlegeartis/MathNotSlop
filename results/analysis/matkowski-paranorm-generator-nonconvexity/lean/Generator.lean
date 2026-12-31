import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
noncomputable section
namespace Matk
open Set Filter
open scoped Topology
def eps : ℝ := 1/100000
def eta : ℝ := 1/10
def f0 (x : ℝ) := x^2/(1+x)
def tent (x : ℝ) := max (1- |x-2|) 0
def f (x : ℝ) := f0 x+eps*tent x
def e0 (x : ℝ) := Real.exp x-1
def cap (x : ℝ) := min x 1
def F (x : ℝ) := e0 x+eta*cap x

structure Good (g : ℝ→ℝ) : Prop where
  zero : g 0=0
  mono : StrictMonoOn g (Ici 0)
  surj : ∀ s ≥ 0, ∃ x ≥ 0,g x=s
  cont : ContinuousOn g (Ici 0)

theorem Good.nonneg {g : ℝ→ℝ} (hg : Good g) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have hh:=hg.mono.monotoneOn (show (0:ℝ)∈Ici 0 by change (0:ℝ) ≤ 0; exact le_rfl) hx hx
  rwa [hg.zero] at hh
theorem Good.pos {g : ℝ→ℝ} (hg : Good g) {x : ℝ} (hx : 0<x) : 0<g x := by
  have hh:=hg.mono (show (0:ℝ)∈Ici 0 by change (0:ℝ) ≤ 0; exact le_rfl) hx.le hx
  rwa [hg.zero] at hh
theorem Good.le_iff {g : ℝ→ℝ} (hg : Good g) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g x ≤ g y ↔ x ≤ y := by
  constructor
  · intro h; by_contra hn
    exact (not_le_of_gt (hg.mono hy hx (lt_of_not_ge hn))) h
  · exact hg.mono.monotoneOn hx hy
theorem Good.lt_iff {g : ℝ→ℝ} (hg : Good g) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g x<g y ↔ x<y := by
  constructor
  · intro h; by_contra hn
    exact (not_le_of_gt h) (hg.mono.monotoneOn hy hx (le_of_not_gt hn))
  · exact hg.mono hx hy
theorem Good.inject {g : ℝ→ℝ} (hg : Good g) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : g x=g y) : x=y := le_antisymm ((hg.le_iff hx hy).1 h.le) ((hg.le_iff hy hx).1 h.ge)

theorem good_of {g : ℝ→ℝ} (h0 : g 0=0) (hm : StrictMonoOn g (Ici 0))
    (hc : ContinuousOn g (Ici 0)) (hu : ∀ s ≥ 0,∃ x ≥ 0,s ≤ g x) : Good g := by
  refine ⟨h0,hm,?_,hc⟩
  intro s hs
  obtain ⟨x,hx,hxs⟩:=hu s hs
  have hI : s∈Icc (g 0) (g x) := ⟨by rwa [h0],hxs⟩
  obtain ⟨z,hz,he⟩:=intermediate_value_Icc hx (hc.mono (fun _ hz=>hz.1)) hI
  exact ⟨z,hz.1,he⟩

-- Actual inverse of the unique nonnegative preimage, extended by 0 on negatives.
def invG {g : ℝ→ℝ} (hg : Good g) (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then Classical.choose (hg.surj s hs) else 0
theorem inv_nonneg {g : ℝ→ℝ} (hg : Good g) (s : ℝ) : 0 ≤ invG hg s := by
  unfold invG; split
  · exact (Classical.choose_spec (hg.surj s ‹0 ≤ s›)).1
  · norm_num
theorem g_inv {g : ℝ→ℝ} (hg : Good g) {s : ℝ} (hs : 0 ≤ s) : g (invG hg s)=s := by
  unfold invG; rw [dif_pos hs]; exact (Classical.choose_spec (hg.surj s hs)).2
theorem inv_g {g : ℝ→ℝ} (hg : Good g) {x : ℝ} (hx : 0 ≤ x) : invG hg (g x)=x :=
  hg.inject (inv_nonneg hg _) hx (g_inv hg (hg.nonneg hx))
theorem inv_zero {g : ℝ→ℝ} (hg : Good g) : invG hg 0=0 := by
  have hh:=inv_g hg (show (0:ℝ) ≥ 0 by norm_num)
  rwa [hg.zero] at hh
theorem inv_pos {g : ℝ→ℝ} (hg : Good g) {s : ℝ} (hs : 0<s) : 0 < invG hg s := by
  have hh := inv_nonneg hg s
  by_contra hn
  have he : invG hg s=0 := le_antisymm (le_of_not_gt hn) hh
  have h := g_inv hg hs.le
  rw [he,hg.zero] at h; linarith
theorem inv_le {g : ℝ→ℝ} (hg : Good g) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s ≤ t) :
    invG hg s ≤ invG hg t := (hg.le_iff (inv_nonneg hg _) (inv_nonneg hg _)).1 (by rwa [g_inv hg hs,g_inv hg ht])
theorem inv_lt {g : ℝ→ℝ} (hg : Good g) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s<t) :
    invG hg s < invG hg t := (hg.lt_iff (inv_nonneg hg _) (inv_nonneg hg _)).1 (by rwa [g_inv hg hs,g_inv hg ht])

-- Elementary base-generator properties, independent of the concavity
-- theorem used later for its transformed addition map.
theorem f0_identity {x : ℝ} (hx : 0 ≤ x) : f0 x=x-1+1/(1+x) := by
  unfold f0; field_simp; ring
theorem f0_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f0 b-f0 a=(b-a)*(1-1/((1+a)*(1+b))) := by
  rw [f0_identity ha,f0_identity hb]; field_simp; ring
theorem f0_mono : StrictMonoOn f0 (Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a:=ha
  have hb' : 0 ≤ b:=hb
  have hP : 1<(1+a)*(1+b) := by nlinarith
  have hD : 0<1-1/((1+a)*(1+b)) := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (by positivity)).2 (by simpa using hP)
  rw [←sub_pos,f0_gap ha' hb']
  exact mul_pos (sub_pos.mpr hab) hD
theorem f0_large_gap {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (3/4:ℝ)*(b-a) ≤ f0 b-f0 a := by
  have hb : 1 ≤ b := ha.trans hab
  have h : 4 ≤ (1+a)*(1+b) := by nlinarith
  have hd : 1/((1+a)*(1+b)) ≤ (1/4:ℝ) := (div_le_iff₀ (by positivity)).2 (by linarith)
  rw [f0_gap (by linarith) (by linarith)]
  calc
    _ ≤ (1-1/((1+a)*(1+b)))*(b-a) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hab)
    _ = _ := by ring
theorem f0_cont : ContinuousOn f0 (Ici 0) := by
  unfold f0
  exact (continuousOn_id.pow 2).div (continuousOn_const.add continuousOn_id) (fun x hx=>by have hx' : 0 ≤ x:=hx; positivity)
theorem f0_good : Good f0 := by
  apply good_of (by norm_num [f0]) f0_mono f0_cont
  intro s hs
  refine ⟨s+1,by positivity,?_⟩
  rw [f0_identity (by positivity)]
  have h : 0 ≤ 1/(1+(s+1)) := by positivity
  linarith

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _
theorem tent_le_one (x : ℝ) : tent x ≤ 1 := max_le (by linarith [abs_nonneg (x-2)]) (by norm_num)
theorem tent_lipschitz (a b : ℝ) : |tent a-tent b| ≤ |a-b| := by
  unfold tent
  calc
    _ ≤ |(1- |a-2|)-(1- |b-2|)| := abs_max_sub_max_le_abs _ _ _
    _=|(|a-2|- |b-2|)| := by rw [show (1- |a-2|)-(1- |b-2|)=-(|a-2|- |b-2|) by ring,abs_neg]
    _ ≤ |(a-2)-(b-2)| := abs_abs_sub_abs_le_abs_sub _ _
    _=|a-b| := by congr 1; ring
theorem tent_below {x : ℝ} (hx : x ≤ 1) : tent x=0 := by
  unfold tent; rw [abs_of_nonpos (by linarith : x-2 ≤ 0),max_eq_right (by linarith)]
theorem tent_above {x : ℝ} (hx : 3 ≤ x) : tent x=0 := by
  unfold tent; rw [abs_of_nonneg (by linarith : 0 ≤ x-2),max_eq_right (by linarith)]
theorem tent_le_x {x : ℝ} (hx : 0 ≤ x) : tent x ≤ x := by
  by_cases hh : x ≤ 1
  · rwa [tent_below hh]
  · linarith [tent_le_one x]
theorem tent_cont : Continuous tent := by unfold tent; exact (continuous_const.sub (continuous_id.sub continuous_const).abs).max continuous_const
theorem f0_le_f (x : ℝ) : f0 x ≤ f x := by unfold f; have h := tent_nonneg x; unfold eps; linarith
theorem f_eq_below {x : ℝ} (hx : x ≤ 1) : f x=f0 x := by unfold f; rw [tent_below hx,mul_zero,add_zero]
theorem f_eq_above {x : ℝ} (hx : 3 ≤ x) : f x=f0 x := by unfold f; rw [tent_above hx,mul_zero,add_zero]
theorem tent_le_two_f0 {x : ℝ} (hx : 0 ≤ x) : tent x ≤ 2*f0 x := by
  by_cases h : x ≤ 1
  · rw [tent_below h]; unfold f0; positivity
  · have hh:=f0_mono.monotoneOn (show (1:ℝ)∈Ici 0 by norm_num) hx (le_of_not_ge h)
    have hh' : (1/2:ℝ) ≤ f0 x := by simpa only [show f0 1=1/2 by norm_num [f0]] using hh
    linarith [tent_le_one x]
theorem f_le_scaled {x : ℝ} (hx : 0 ≤ x) : f x ≤ (1+2*eps)*f0 x := by
  have hh:=mul_le_mul_of_nonneg_left (tent_le_two_f0 hx) (by norm_num [eps] : 0 ≤ eps)
  unfold f; nlinarith
theorem f_mono_large {a b : ℝ} (ha : 1 ≤ a) (hab : a<b) : f a<f b := by
  have h:=f0_large_gap ha hab.le
  have hh:=(abs_le.mp (tent_lipschitz b a)).1
  rw [abs_of_nonneg (sub_nonneg.mpr hab.le)] at hh
  have hh': eps*(-(b-a)) ≤ eps*(tent b-tent a) := mul_le_mul_of_nonneg_left hh (by norm_num [eps] : 0 ≤ eps)
  unfold f eps at *
  linarith
theorem f_mono : StrictMonoOn f (Ici 0) := by
  intro a ha b hb hab
  by_cases hb1 : b ≤ 1
  · rw [f_eq_below (hab.le.trans hb1),f_eq_below hb1]
    exact f0_mono ha hb hab
  · by_cases ha1 : 1 ≤ a
    · exact f_mono_large ha1 hab
    · have h1 : a<1 := lt_of_not_ge ha1
      have h2 : (1:ℝ)<b := lt_of_not_ge hb1
      have h3 := f0_mono ha (show (1:ℝ)∈Ici 0 by norm_num) h1
      have h4:=f_mono_large le_rfl h2
      rw [f_eq_below le_rfl] at h4
      rw [f_eq_below h1.le]
      exact h3.trans h4
theorem f_good : Good f := by
  apply good_of (by norm_num [f,f0,tent]) f_mono (f0_cont.add (continuousOn_const.mul tent_cont.continuousOn))
  intro s hs
  obtain ⟨x,hx,hh⟩:=f0_good.surj s hs
  exact ⟨x,hx,hh.symm ▸ f0_le_f x⟩

theorem F_mono : StrictMonoOn F (Ici 0) := by
  intro a ha b hb hab
  have hh := Real.exp_lt_exp.mpr hab
  have hc : cap a ≤ cap b := min_le_min_right _ hab.le
  have he := mul_le_mul_of_nonneg_left hc (by norm_num [eta] : 0 ≤ eta)
  unfold F e0; linarith
theorem F_cont : Continuous F := by
  unfold F e0 cap
  exact (Real.continuous_exp.sub continuous_const).add (continuous_const.mul (continuous_id.min continuous_const))
theorem F_good : Good F := by
  apply good_of (by norm_num [F,e0,cap]) F_mono F_cont.continuousOn
  intro s hs
  refine ⟨s,hs,?_⟩
  have he:=Real.add_one_le_exp s
  have hh : 0 ≤ eta*cap s := by unfold eta cap; positivity
  unfold F e0; linarith

-- Explicit finite rational midpoint, inside the strictly positive domain.
theorem f_nonconvex : ¬ ConvexOn ℝ (Ioi 0) f := by
  intro h
  have hh:=h.2 (x:=2-eps) (y:=2+eps) (by unfold eps; norm_num : 2-eps∈Ioi (0:ℝ))
    (by unfold eps; norm_num : 2+eps∈Ioi (0:ℝ))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  have he : (1/2:ℝ) • (2-eps)+(1/2:ℝ) • (2+eps)=2 := by simp [smul_eq_mul]; ring
  rw [he] at hh
  norm_num [f,f0,eps,tent,smul_eq_mul] at hh

-- Exact finite-slope asymptotic on the nonnegative half-line.
theorem f_slope : Tendsto (fun x : ℝ=>f x/x) atTop (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ=>(1+x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h1 : Tendsto (fun x : ℝ=>1-(1+x)⁻¹) atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℝ=> (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hc.sub ht
  apply h1.congr'
  filter_upwards [eventually_ge_atTop (3:ℝ)] with x hx
  have h0: x≠0 := by linarith
  have h1 : 1+x≠0 := by linarith
  rw [f_eq_above hx]
  unfold f0
  field_simp [h0,h1]
  <;> ring

theorem F_slope : Tendsto (fun x : ℝ=>F x/x) atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁:=fun x : ℝ=>x/2) _ (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hq:=Real.quadratic_le_exp_of_nonneg (show 0 ≤ x by linarith)
  have hh : 0 ≤ eta*cap x := by unfold eta cap; positivity
  apply (le_div_iff₀ (show 0<x by linarith)).2
  unfold F e0
  nlinarith

#print axioms Matk.f0_good
#print axioms Matk.f_good
#print axioms Matk.F_good
#print axioms Matk.f_nonconvex
#print axioms Matk.f_slope
#print axioms Matk.F_slope
