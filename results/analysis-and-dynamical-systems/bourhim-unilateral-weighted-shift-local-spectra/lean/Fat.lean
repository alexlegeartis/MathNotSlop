import PeakBounds
import Propagation
import AnalyticInput
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

lemma three_exp (three : ThreeInput) (P : ℂ[X]) (z : ℂ) {s : ℝ} (hs : 0<s)
    (u v : ℝ) (hu : DiskBound P.eval z s (Real.exp u))
    (hv : DiskBound P.eval z (4*s) (Real.exp v)) :
    DiskBound P.eval z (2*s) (Real.exp ((u+v)/2)) := by
  intro w hw
  have H := three P z s _ _ hs (Real.exp_pos _) (Real.exp_pos _) hu hv w hw
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [← Real.exp_nat_mul]
  norm_num
  rw [show (2:ℝ)*((u+v)/2)=u+v by ring,Real.exp_add]
  exact H

namespace Weights
variable (W : Weights)
theorem no_local_inside (three : ThreeInput) (co : CoeffInput)
    (hr : W.r=W.r3) (x : H) (hx : x≠0) (z : ℂ) (hz : ‖z‖<W.r) :
    z∉W.LocalRes x := by
  intro hres
  obtain ⟨d,hd,g,hg,he⟩ := hres
  let R := ‖z‖
  let s := min (d/2) ((W.r-R)/8)
  have hs : 0<s := lt_min (by positivity) (by linarith)
  have hsd : s<d := (min_le_left _ _).trans_lt (by linarith)
  have hR : 0≤R := norm_nonneg _
  have hRr : R+4*s<W.r := by
    have H := min_le_right (d/2) ((W.r-R)/8)
    change s≤_ at H
    linarith
  let a := R+s
  have ha : 0<a := by linarith
  have har : a<W.r := by linarith
  have hR' : R+4*s≥0 := by linarith
  obtain ⟨t0,ht0,htr⟩ := exists_between har
  have ht0p : 0<t0 := ha.trans ht0
  let c := Real.log (t0/a)/2
  have hc : 0<c := by
    have H := Real.log_pos ((one_lt_div ha).mpr ht0)
    dsimp [c]; positivity
  have hcEq : a/t0=Real.exp (-2*c) := by
    rw [show -2*c= -Real.log (t0/a) by unfold c; ring,Real.exp_neg,
      Real.exp_log (div_pos ht0p ha)]
    field_simp
  obtain ⟨N,hN⟩ := exists_nat_gt (R/s+1)
  have hNp : 0<N := by
    have h := div_nonneg hR hs.le
    have h' : (0:ℝ)<N := by linarith
    exact_mod_cast h'
  have hstep : R≤N*s := by
    apply (div_le_iff₀ hs).mp
    linarith
  let δ := c/(2*4^N)
  have hδ : 0<δ := by positivity
  have hrt : W.r/Real.exp (δ/2)<W.r := by
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have h1 := Real.one_lt_exp_iff.mpr (show 0<δ/2 by positivity)
    have h2 := mul_lt_mul_of_pos_left h1 (ha.trans har)
    simpa using h2
  obtain ⟨t,htt,htr'⟩ := exists_between (max_lt htr hrt)
  have ht : 0<t := ht0p.trans ((le_max_left _ _).trans_lt htt)
  have ht0t : t0<t := (le_max_left _ _).trans_lt htt
  have htv : W.r<t*Real.exp (δ/2) :=
    (div_lt_iff₀ (Real.exp_pos _)).mp ((le_max_right _ _).trans_lt htt)
  obtain ⟨v,hv,hv'⟩ := exists_between htv
  have hv0 : 0<v := (ha.trans har).trans hv
  have hvt : v/t≤Real.exp (δ/2) := (div_le_iff₀ ht).mpr (by linarith)
  obtain ⟨_,C,hC,hpower⟩ := exp_bound_gt W.r_good hv
  have hsubset : Metric.closedBall z s⊆Metric.ball z d := Metric.closedBall_subset_ball hsd
  obtain ⟨M0,hM0⟩ := bddAbove_def.mp ((isCompact_closedBall z s).bddAbove_image (hg.continuousOn.mono hsubset).norm)
  let M := max 1 M0
  have hM : 0≤M := zero_le_one.trans (le_max_left _ _)
  have hMbound : ∀ w∈Metric.closedBall z s,‖g w‖≤M :=
    fun w hw=>(hM0 _ ⟨w,hw,rfl⟩).trans (le_max_right _ _)
  have hfreq := frequently_gt (a:=W.beta) ht (show t<rate W.beta by change t<W.r3; rw [← hr]; exact htr')
  let B := ‖x‖*C*(1-(R+4*s)/v)⁻¹
  have hB : 0≤B := by
    unfold B
    apply mul_nonneg (by positivity)
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr ((div_le_one hv0).mpr (hRr.trans hv).le)
  have hsmall : ∀ᶠ n : ℕ in atTop, t^n<W.beta n →
       DiskBound (polyPart (W.coef x) n).eval z s (Real.exp (-c*n)) := by
    filter_upwards [eventually_const_le_exp (M*a) hc] with n hn hp w hw
    have hwa : ‖w‖≤a := by
      have htri := norm_le_norm_add_norm_sub z w
      rw [norm_sub_rev] at htri
      have HH := Metric.mem_closedBall.mp hw
      rw [dist_eq_norm] at HH
      unfold a R
      linarith
    have H := W.local_bound x ha.le ht hM hp w hwa (g w) (hMbound w hw) (he w (hsubset hw))
    apply H.trans
    have hratio : a/t≤Real.exp (-2*c) :=
      (div_le_div_of_nonneg_left ha.le ht0p ht0t.le).trans (le_of_eq hcEq)
    calc
      _ ≤ Real.exp (c*n)*(Real.exp (-2*c))^n :=
        mul_le_mul hn (pow_le_pow_left₀ (by positivity) hratio _) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  have hbig : ∀ᶠ n : ℕ in atTop, t^n<W.beta n →
       DiskBound (polyPart (W.coef x) n).eval 0 (R+4*s) (Real.exp (δ*n)) := by
    filter_upwards [eventually_const_le_exp B (show 0<δ/2 by positivity)] with n hn hp w hw
    have hw' : ‖w‖≤R+4*s := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    apply (W.global_bound x hR' ht (hRr.trans hv) hC hpower hp w hw').trans
    change B*(v/t)^n≤_
    calc
      _ ≤ Real.exp (δ/2*n)*(Real.exp (δ/2))^n :=
        mul_le_mul hn (pow_le_pow_left₀ (div_nonneg hv0.le ht.le) hvt _) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  obtain ⟨k,hk⟩ : ∃ k : ℕ,x k≠0 := by
    by_contra! h
    apply hx
    apply lp.ext
    funext k
    exact h k
  have hcpos : 0<‖W.coef x k‖ := norm_pos_iff.mpr (fun H=>hk ((W.coef_eq_zero x k).mp H))
  have hbase : Real.exp (-c/4^N)<1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (by positivity))
  have hlim : Tendsto (fun n : ℕ=>Real.exp (-c*n/4^N)/(s^k)) atTop (𝓝 0) := by
    have H := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hbase
    have H' := H.div_const (s^k)
    convert H' using 1
    · ext n
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    · simp
  have hvanish := hlim.eventually (gt_mem_nhds hcpos)
  obtain ⟨n,hpn,hsn,hbn,hnk,hvn⟩ := (hfreq.and_eventually (hsmall.and (hbig.and ((eventually_ge_atTop k).and hvanish)))).exists
  have hfinal := disk_chain (polyPart (W.coef x) n).eval z (s:=s) (c:=c) (δ:=δ) (N:=N)
    hNp le_rfl hs hstep hc (Nat.cast_nonneg n) le_rfl (hsn hpn) (hbn hpn)
    (fun z' _ u v hu hv=>three_exp three _ z' hs u v hu hv)
  have hcoef := co (polyPart (W.coef x) n) s _ hs
    (fun w hw=>hfinal w (by simpa only [Metric.mem_closedBall,dist_zero_right] using hw.le)) k
  rw [coeff_partial,if_pos hnk] at hcoef
  exact (not_lt_of_ge hcoef) hvn

theorem equality_fat (three : ThreeInput) (co : CoeffInput) (sp : SpectrumInput)
    (loc : LocalInput) (h : W.r=W.r3) : W.Fat := by
  intro x hx
  rw [disk_spectrum sp W]
  apply le_antisymm
  · rw [← disk_spectrum sp W]
    exact (loc W x hx).2
  · by_cases hr0 : W.r=0
    · rw [hr0,Metric.closedBall_zero]
      exact Set.singleton_subset_iff.mpr (loc W x hx).1
    · have hp : 0<W.r := lt_of_le_of_ne W.r_nonneg (Ne.symm hr0)
      rw [← closure_ball _ (ne_of_gt hp)]
      refine (W.local_closed x).closure_subset_iff.mpr ?_
      intro z hz
      exact W.no_local_inside three co h x hx z (by simpa only [Metric.mem_ball,dist_zero_right] using hz)

theorem equivalence (three : ThreeInput) (co : CoeffInput) (sp : SpectrumInput)
    (loc : LocalInput) (dc : DunfordInput) :
    (W.Fat↔W.CondC) ∧ (W.CondC↔W.r=W.r3) := by
  refine ⟨⟨W.fat_C,fun h=>W.equality_fat three co sp loc (dunford_eq dc W h)⟩,
    ⟨dunford_eq dc W,fun h=>W.fat_C (W.equality_fat three co sp loc h)⟩⟩
end Weights
end
end Bourhim
