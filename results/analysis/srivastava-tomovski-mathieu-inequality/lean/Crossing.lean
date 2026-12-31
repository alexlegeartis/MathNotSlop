import Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

namespace ST
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

def U : Set ℝ := Ioi 0

def dens (x s : ℝ) : ℝ := A (F x*s)*Real.exp (-x*F x*s)

theorem dens_pos {x s : ℝ} (hx : 0≤x) (hs : 0<s) : 0<dens x s :=
  mul_pos (A_pos (mul_pos (F_pos hx) hs)) (Real.exp_pos _)

theorem dens_cont {x : ℝ} (hx : 0≤x) : ContinuousOn (dens x) U := by
  unfold dens
  apply ContinuousOn.mul
  · apply A_cont.comp (continuousOn_const.mul continuousOn_id)
    intro s hs
    exact mul_pos (F_pos hx) hs
  · fun_prop

def G (x y s : ℝ) : ℝ := (Real.log (dens y s)-Real.log (dens x s))/s

theorem G_cont {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : ContinuousOn (G x y) U := by
  unfold G
  refine ContinuousOn.div (((dens_cont hy).log (fun s hs=>(dens_pos hy hs).ne')).sub ((dens_cont hx).log (fun s hs=>(dens_pos hx hs).ne'))) continuousOn_id ?_
  intro s hs
  exact (show 0<s from hs).ne'

theorem G_formula {x y s : ℝ} (hx : 0≤x) (hy : 0≤y) (hs : 0<s) :
    G x y s = (Real.log (A (F y*s))-Real.log (A (F x*s)))/s - (y*F y-x*F x) := by
  unfold G dens
  rw [Real.log_mul (A_pos (mul_pos (F_pos hy) hs)).ne' (Real.exp_pos _).ne',
    Real.log_mul (A_pos (mul_pos (F_pos hx) hs)).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]
  field_simp [hs.ne']
  ring

/-- Elementary secant form of the paper's integrated derivative argument.
As both positive endpoints of a strict-concave secant move to the right,
its slope strictly decreases. -/
theorem secant_shift {f : ℝ→ℝ} (hf : StrictConcaveOn ℝ U f)
    {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hac : a<c) (hbd : b<d) (hcd : c<d) :
    (f d-f c)/(d-c)<(f b-f a)/(b-a) := by
  have hb : b∈U := ha.trans hab
  have hc : c∈U := ha.trans hac
  have hd : d∈U := (ha.trans hab).trans hbd
  have h1 := hf.secant_strict_mono (a:=a) (x:=b) (y:=d) ha hb hd hab.ne' (hab.trans hbd).ne' hbd
  have h2 := hf.secant_strict_mono (a:=d) (x:=a) (y:=c) hd ha hc (hab.trans hbd).ne hcd.ne hac
  have he (u v : ℝ) : (f u-f v)/(u-v)=(f v-f u)/(v-u) := by
    rw [← neg_div_neg_eq (f u-f v) (u-v)]
    congr 1 <;> ring
  rw [he c d,he a d] at h2
  exact h2.trans h1

theorem G_strict_mono (hA : StrictConcaveOn ℝ U (Real.log ∘ A))
    {x y : ℝ} (hx : 0≤x) (hxy : x<y) : StrictMonoOn (G x y) U := by
  have hy : 0≤y := hx.trans hxy.le
  have hF := F_strict_anti hx hxy
  intro s hs t ht hst
  have hs' : 0<s := hs
  have ht' : 0<t := ht
  have hFx := F_pos hx
  have hFy := F_pos hy
  have hh := secant_shift hA (a:=F y*s) (b:=F x*s) (c:=F y*t) (d:=F x*t)
    (mul_pos hFy hs') (mul_lt_mul_of_pos_right hF hs')
    (mul_lt_mul_of_pos_left hst hFy) (mul_lt_mul_of_pos_left hst hFx)
    (mul_lt_mul_of_pos_right hF ht')
  simp only [Function.comp_apply] at hh
  have hp : 0<F x-F y := sub_pos.mpr hF
  have hm := mul_lt_mul_of_pos_left hh hp
  have e1 : (F x-F y)*((Real.log (A (F x*t))-Real.log (A (F y*t)))/(F x*t-F y*t)) =
      (Real.log (A (F x*t))-Real.log (A (F y*t)))/t := by
    rw [show F x*t-F y*t=(F x-F y)*t by ring]
    field_simp [hp.ne',ht'.ne']
  have e2 : (F x-F y)*((Real.log (A (F x*s))-Real.log (A (F y*s)))/(F x*s-F y*s)) =
      (Real.log (A (F x*s))-Real.log (A (F y*s)))/s := by
    rw [show F x*s-F y*s=(F x-F y)*s by ring]
    field_simp [hp.ne',hs'.ne']
  rw [e1,e2] at hm
  rw [G_formula hx hy hs',G_formula hx hy ht']
  simp only [sub_div] at hm ⊢
  linarith

theorem G_neg_iff {x y s : ℝ} (hx : 0≤x) (hy : 0≤y) (hs : 0<s) :
    G x y s<0 ↔ dens y s<dens x s := by
  unfold G
  rw [div_neg_iff]
  have hp := dens_pos hx hs
  have hq := dens_pos hy hs
  simp only [hs,not_lt_of_ge hs.le,and_false,or_false,false_or,and_true,sub_lt_zero]
  exact Real.log_lt_log_iff hq hp

theorem G_pos_iff {x y s : ℝ} (hx : 0≤x) (hy : 0≤y) (hs : 0<s) :
    0<G x y s ↔ dens x s<dens y s := by
  unfold G
  rw [div_pos_iff]
  have hp := dens_pos hx hs
  have hq := dens_pos hy hs
  simp only [hs,not_lt_of_ge hs.le,and_false,or_false,and_true,sub_pos]
  exact Real.log_lt_log_iff hp hq

/-- Strict positivity of an integrable continuous nonnegative function
on the positive half-line, if it is positive at one interior point. -/
theorem pos_integral {f : ℝ→ℝ} (hi : IntegrableOn f U)
    (hc : ContinuousOn f U) (hn : ∀ s∈U, 0≤f s)
    {c : ℝ} (hcu : c∈U) (hp : 0<f c) : 0<∫ s in U, f s := by
  have hms : MeasurableSet U := measurableSet_Ioi
  have hnae : 0≤ᵐ[volume.restrict U] f := (ae_restrict_iff' hms).mpr (Eventually.of_forall hn)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnae hi).2
  have hnh : U∈𝓝 c := isOpen_Ioi.mem_nhds hcu
  have hcont := hc.continuousAt hnh
  have he : Function.support f∈𝓝 c := hcont.eventually_ne hp.ne'
  exact Measure.measure_pos_of_mem_nhds volume (inter_mem he hnh)

/-- Equal masses plus a strictly increasing normalized log ratio imply an
interior crossing with negative sign to its left and positive to its right. -/
theorem crossing (hA : StrictConcaveOn ℝ U (Real.log ∘ A))
    {x y : ℝ} (hx : 0≤x) (hxy : x<y)
    (hix : IntegrableOn (dens x) U) (hiy : IntegrableOn (dens y) U)
    (hmx : ∫ s in U, dens x s = 1) (hmy : ∫ s in U, dens y s = 1) :
    ∃ c : ℝ, 0<c ∧
      (∀ s, 0<s → s<c → dens y s<dens x s) ∧
      (∀ s, c<s → dens x s<dens y s) := by
  have hy := hx.trans hxy.le
  have hg := G_strict_mono hA hx hxy
  have hneg : ∃ a : ℝ, 0<a ∧ G x y a<0 := by
    by_contra! hno
    have hnn : ∀ s∈U, 0≤dens y s-dens x s := by
      intro s hs
      apply sub_nonneg.mpr
      exact le_of_not_gt (fun h => not_lt_of_ge (hno s hs) ((G_neg_iff hx hy hs).2 h))
    have hgt : 0<G x y 2 := (hno 1 (by norm_num)).trans_lt (hg (by norm_num [U]) (by norm_num [U]) (by norm_num))
    have hp := pos_integral (hiy.sub hix) ((dens_cont hy).sub (dens_cont hx)) hnn
      (c:=2) (by norm_num [U]) (sub_pos.mpr ((G_pos_iff hx hy (by norm_num)).1 hgt))
    change 0<∫ s in U, dens y s-dens x s at hp
    rw [integral_sub hiy hix,hmy,hmx,sub_self] at hp
    exact lt_irrefl _ hp
  have hpos : ∃ b : ℝ, 0<b ∧ 0<G x y b := by
    by_contra! hno
    have hnn : ∀ s∈U, 0≤dens x s-dens y s := by
      intro s hs
      apply sub_nonneg.mpr
      exact le_of_not_gt (fun h => not_lt_of_ge (hno s hs) ((G_pos_iff hx hy hs).2 h))
    have hlt : G x y 1<0 := (hg (by norm_num [U]) (by norm_num [U]) (by norm_num)).trans_le (hno 2 (by norm_num))
    have hp := pos_integral (hix.sub hiy) ((dens_cont hx).sub (dens_cont hy)) hnn
      (c:=1) (by norm_num [U]) (sub_pos.mpr ((G_neg_iff hx hy (by norm_num)).1 hlt))
    change 0<∫ s in U, dens x s-dens y s at hp
    rw [integral_sub hix hiy,hmx,hmy,sub_self] at hp
    exact lt_irrefl _ hp
  obtain ⟨a,ha,han⟩ := hneg
  obtain ⟨b,hb,hbp⟩ := hpos
  have hab : a<b := by
    by_contra! hh
    rcases eq_or_lt_of_le hh with he|hl
    · rw [he] at hbp; linarith
    · linarith [hg hb ha hl]
  have hsubset : Icc a b ⊆ U := fun t ht=>ha.trans_le ht.1
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hab.le ((G_cont hx hy).mono hsubset)
    (show (0:ℝ)∈Icc (G x y a) (G x y b) from ⟨han.le,hbp.le⟩)
  have hc' : 0<c := hsubset hc
  refine ⟨c,hc',?_,?_⟩
  · intro s hs hsc
    exact (G_neg_iff hx hy hs).1 (by rw [← he]; exact hg hs hc' hsc)
  · intro s hs
    have hs' := hc'.trans hs
    exact (G_pos_iff hx hy hs').1 (by rw [← he]; exact hg hc' hs' hs)

/-- Once normalized densities have a strict one-crossing, every strictly
increasing continuous integrable test has a strictly larger expectation. -/
theorem strict_expectation {p q w : ℝ→ℝ}
    (hp : IntegrableOn p U) (hq : IntegrableOn q U)
    (hwp : IntegrableOn (fun s => w s*p s) U)
    (hwq : IntegrableOn (fun s => w s*q s) U)
    (hcp : ContinuousOn p U) (hcq : ContinuousOn q U) (hcw : ContinuousOn w U)
    (he : ∫ s in U, p s = ∫ s in U, q s)
    (hwm : StrictMonoOn w U) {c : ℝ} (hc : 0<c)
    (hlo : ∀ s, 0<s → s<c → q s<p s) (hhi : ∀ s, c<s → p s<q s) :
    (∫ s in U, w s*p s)<∫ s in U, w s*q s := by
  let f := fun s => (w s-w c)*(q s-p s)
  have heq : f = (fun s=>w s*q s-w s*p s-w c*q s+w c*p s) := by funext s; dsimp [f]; ring
  have hi : IntegrableOn f U := by rw [heq]; exact ((hwq.sub hwp).sub (hq.const_mul (w c))).add (hp.const_mul (w c))
  have hcont : ContinuousOn f U := (hcw.sub continuousOn_const).mul (hcq.sub hcp)
  have hnn : ∀ s∈U, 0≤f s := by
    intro s hs
    rcases lt_trichotomy s c with h|rfl|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hwm hs hc h).le) (sub_nonpos.mpr (hlo s hs h).le)
    · simp [f]
    · exact mul_nonneg (sub_nonneg.mpr (hwm hc hs h).le) (sub_nonneg.mpr (hhi s h).le)
  have ht : c<c+1 := by linarith
  have hu : c+1∈U := hc.trans ht
  have hp' : 0<f (c+1) := mul_pos (sub_pos.mpr (hwm hc hu ht)) (sub_pos.mpr (hhi _ ht))
  have hI := pos_integral hi hcont hnn hu hp'
  rw [heq] at hI
  change 0 < ∫ s in U, (((fun s=>w s*q s)-(fun s=>w s*p s))-(fun s=>w c*q s)) s + w c*p s at hI
  rw [integral_add ((hwq.sub hwp).sub (hq.const_mul (w c))) (hp.const_mul (w c))] at hI
  change 0 < (∫ s in U, ((fun s=>w s*q s)-(fun s=>w s*p s)) s-w c*q s) + _ at hI
  rw [integral_sub (hwq.sub hwp) (hq.const_mul (w c))] at hI
  change 0 < ((∫ s in U, w s*q s-w s*p s) - _) + _ at hI
  rw [integral_sub hwq hwp,integral_const_mul,integral_const_mul,he] at hI
  linarith

end
end ST
