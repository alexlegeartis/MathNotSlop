import Classical
open scoped ContDiff
open Set Filter Topology
namespace GammaRatio
noncomputable section

lemma log_G_div_hasDeriv (gp:GammaTheory) {h x:ℝ} (hh:0<h) (hx:0<x) :
    HasDerivAt (fun y=>Real.log (G h y/y)) (laplace (q h) x-1/x) x := by
  have hG := G_pos hh hx
  have hd := ((G_hasDeriv gp hh hx).div (hasDerivAt_id x) hx.ne').log (div_pos hG hx).ne'
  convert hd using 1 <;> first | rfl | (simp only [id_eq,mul_one,Pi.div_apply]; field_simp [hx.ne',hG.ne'] <;> ring)
lemma G_div_cm (lp:LaplaceTheory) (ct:ClassesTheory) (gp:GammaTheory) {h:ℝ} (hh:1≤h) :
    CM (fun x=>G h x/x) := by
  have hh0 : 0<h := by linarith
  apply ct.logcm (fun x=>G h x/x) ((R_smooth gp hh0 (1/h)).div contDiffOn_id (fun x hx=>(show 0<x from hx).ne')) (fun x hx=>div_pos (G_pos hh0 hx) hx)
  apply cm_congr (lp.cm _ (one_sub_q_bounded hh))
  intro x hx
  rw [(log_G_div_hasDeriv gp hh0 hx).deriv,lp.one_sub (q h) (q_bounded hh) (fun u hu=>q_le_one hh hu) x hx]
  ring

lemma P_positive (lp:LaplaceTheory) (gp:GammaTheory) {h x:ℝ} (hh:1≤h) (hx:0<x) : 0<P h x := by
  unfold P
  rw [(G_hasDeriv gp (show 0<h by linarith) hx).deriv]
  exact mul_pos (G_pos (by linarith) hx) (lp.positive (q h) (q_bounded hh) (fun u hu=>q_pos (by linarith) hu.le) x hx)

lemma P_hasDeriv (lp:LaplaceTheory) (gp:GammaTheory) {h x:ℝ} (hh:1≤h) (hx:0<x) :
    HasDerivAt (P h) (-(G h x*laplace (A h) x)) x := by
  have hh0 : 0<h := by linarith
  have hd := (G_hasDeriv gp hh0 hx).mul (lp.diff (q h) (q_bounded hh) x hx)
  have he : HasDerivAt (fun x=>G h x*laplace (q h) x) (-(G h x*laplace (A h) x)) x := by
    rw [A_laplace lp hh hx]
    convert hd using 1 <;> first | rfl | ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (G_hasDeriv gp hh0 hy).deriv

/-- The nontrivial h>1 sufficiency direction, with the actual A bound proved in Defect. -/
theorem G_Bernstein_gt_one (lp:LaplaceTheory) (ct:ClassesTheory) (gp:GammaTheory)
    (cv:KernelLogConvex) {h:ℝ} (hh:1<h) : BF (G h) := by
  have hGsmooth := R_smooth gp (show 0<h by linarith) (1/h)
  have hPsmooth : ContDiffOn ℝ ∞ (P h) (Ioi 0) :=
    hGsmooth.deriv_of_isOpen isOpen_Ioi (by simp)
  have hA := lp.increasing_cm (A h) (A_mono cv hh) (A_zero h) (fun u hu=>A_bounds cv hh hu)
  have hm := ct.cm_mul _ _ (G_div_cm lp ct gp hh.le) hA
  have hPcm : CM (fun x=> -deriv (P h) x) := by
    apply cm_congr hm
    intro x hx
    rw [(P_hasDeriv lp gp hh.le hx).deriv,neg_neg]
    field_simp [hx.ne']
  exact ⟨fun x hx=>(G_pos (show 0<h by linarith) hx).le,hGsmooth,
    cm_of_negative_deriv hPsmooth (fun x hx=>(P_positive lp gp hh.le hx).le) hPcm⟩

lemma ceil_pos {h:ℝ} (hh:0<h) : 0<⌈h⌉₊ := Nat.ceil_pos.mpr hh
lemma ceil_one {h:ℝ} (hh:0<h) (hh':h≤1) : ⌈h⌉₊=1 := by
  exact le_antisymm (Nat.ceil_le.mpr (by simpa using hh')) (ceil_pos hh)

lemma bf_sufficient (p:LogGammaPrior) (lp:LaplaceTheory) (ct:ClassesTheory) (gp:GammaTheory)
    (cv:KernelLogConvex) {h a:ℝ} (hh:0<h) (ha:0<a) (ha1:a≤1) (hah:h*a≤1) : BF (R h a) := by
  by_cases hh1:h≤1
  · apply ct.cbf_bf
    apply pick_sufficient p hh ha
    simpa [ceil_one hh hh1] using ha1
  · have hh1 : 1<h := lt_of_not_ge hh1
    have hb := ct.bf_pow (G h) (G_Bernstein_gt_one lp ct gp cv hh1) (h*a) (mul_pos hh ha) hah
    exact bf_congr hb (fun x hx=>(power_reduce hh a hx).symm)

end
end GammaRatio
