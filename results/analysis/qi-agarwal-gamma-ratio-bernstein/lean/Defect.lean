import Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open Set Filter Topology MeasureTheory intervalIntegral
namespace GammaRatio
noncomputable section

def logq (h u:ℝ) : ℝ := Real.log (q h u)
def logrs (h s u:ℝ) : ℝ := logq h (s*u)+logq h ((1-s)*u)-logq h u
def rs (h s u:ℝ) : ℝ := q h (s*u)*q h ((1-s)*u)/q h u

def J (h u:ℝ) : ℝ := ∫ s in (0:ℝ)..1, 1-rs h s u
def A (h u:ℝ) : ℝ := u*q h u*J h u
def convolution (f:ℝ→ℝ) (u:ℝ) : ℝ := u*(∫ s in (0:ℝ)..1, f (s*u)*f ((1-s)*u))

lemma logq_zero (h:ℝ) : logq h 0=0 := by simp [logq,q_zero]
lemma rs_exp {h s u:ℝ} (hh:0<h) (hs0:0≤s) (hs1:s≤1) (hu:0≤u) :
    rs h s u=Real.exp (logrs h s u) := by
  unfold rs logrs logq
  rw [Real.exp_sub,Real.exp_add,Real.exp_log (q_pos hh (mul_nonneg hs0 hu)),
    Real.exp_log (q_pos hh (mul_nonneg (sub_nonneg.mpr hs1) hu)),Real.exp_log (q_pos hh hu)]
lemma logq_weight {h s u:ℝ} (cv:KernelLogConvex) (hh:1<h) (hs0:0≤s) (hs1:s≤1) (hu:0≤u) :
    logq h (s*u)≤s*logq h u := by
  have hcv := (cv h hh).2 (show u∈Ici 0 from hu) (show (0:ℝ)∈Ici 0 from (le_rfl : (0:ℝ)≤0)) hs0
    (sub_nonneg.mpr hs1) (by ring : s+(1-s)=1)
  change logq h (s*u+(1-s)*0)≤s*logq h u+(1-s)*logq h 0 at hcv
  simpa [logq_zero] using hcv
lemma logrs_le_zero {h s u:ℝ} (cv:KernelLogConvex) (hh:1<h) (hs0:0≤s) (hs1:s≤1) (hu:0≤u) :
    logrs h s u≤0 := by
  unfold logrs
  linarith [logq_weight cv hh hs0 hs1 hu,
    logq_weight cv hh (sub_nonneg.mpr hs1) (by linarith : 1-s≤1) hu]
lemma rs_nonneg {h s u:ℝ} (hh:0<h) (hs0:0≤s) (hs1:s≤1) (hu:0≤u) : 0≤rs h s u := by
  rw [rs_exp hh hs0 hs1 hu]; positivity
lemma rs_le_one {h s u:ℝ} (cv:KernelLogConvex) (hh:1<h) (hs0:0≤s) (hs1:s≤1) (hu:0≤u) : rs h s u≤1 := by
  rw [rs_exp (by linarith : 0<h) hs0 hs1 hu]
  exact Real.exp_le_one_iff.2 (logrs_le_zero cv hh hs0 hs1 hu)

lemma logq_deriv_mono {h:ℝ} (cv:KernelLogConvex) (hh:1<h) :
    MonotoneOn (deriv (logq h)) (Ioi 0) := by
  have hcv : ConvexOn ℝ (Ioi 0) (logq h) := (cv h hh).subset Ioi_subset_Ici_self (convex_Ioi 0)
  exact hcv.monotoneOn_deriv (fun u hu=>logq_diff (by linarith) hu)
lemma logrs_derivative {h s u:ℝ} (hh:0<h) (hs0:0<s) (hs1:s<1) (hu:0<u) :
    HasDerivAt (logrs h s)
      (s*deriv (logq h) (s*u)+(1-s)*deriv (logq h) ((1-s)*u)-deriv (logq h) u) u := by
  have ha := ((logq_diff hh (mul_pos hs0 hu)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul s))
  have hb := ((logq_diff hh (mul_pos (sub_pos.mpr hs1) hu)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul (1-s)))
  have hc := (logq_diff hh hu).hasDerivAt
  have hd := (ha.add hb).sub hc
  change HasDerivAt (logrs h s) (deriv (logq h) (s*u)*(s*1)+deriv (logq h) ((1-s)*u)*((1-s)*1)-deriv (logq h) u) u at hd
  convert hd using 1
  simp only [mul_one,logq]
  ring
lemma logrs_anti {h s:ℝ} (cv:KernelLogConvex) (hh:1<h) (hs0:0<s) (hs1:s<1) :
    AntitoneOn (logrs h s) (Ioi 0) := by
  have hd (u:ℝ) (hu:0<u) := logrs_derivative (show 0<h by linarith) hs0 hs1 hu
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro u hu; exact (hd u hu).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; intro u hu; exact (hd u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]; intro u hu
    change 0<u at hu
    rw [(hd u hu).deriv]
    have hmono := logq_deriv_mono cv hh
    have ha := hmono (show s*u∈Ioi 0 from mul_pos hs0 hu) hu (by nlinarith : s*u≤u)
    have hb := hmono (show (1-s)*u∈Ioi 0 from mul_pos (sub_pos.mpr hs1) hu) hu (by nlinarith : (1-s)*u≤u)
    have hc := mul_le_mul_of_nonneg_left ha hs0.le
    have he := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs1.le)
    linarith

lemma rs_anti {h s:ℝ} (cv:KernelLogConvex) (hh:1<h) (hs0:0≤s) (hs1:s≤1) :
    AntitoneOn (rs h s) (Ici 0) := by
  have hh0 : 0<h := by linarith
  intro u hu v hv huv
  change 0≤u at hu
  change 0≤v at hv
  rcases hu.eq_or_lt with he|hu
  · rw [←he]
    have h : rs h s 0=1 := by simp [rs,q_zero]
    rw [h]; exact rs_le_one cv hh hs0 hs1 hv
  have hv : 0<v := hu.trans_le huv
  rcases hs0.eq_or_lt with hs|hs0
  · rw [←hs]
    simp [rs,q_zero,(q_pos hh0 hu.le).ne',(q_pos hh0 hv.le).ne']
  rcases hs1.eq_or_lt with hs|hs1
  · rw [hs]
    simp [rs,q_zero,(q_pos hh0 hu.le).ne',(q_pos hh0 hv.le).ne']
  rw [rs_exp hh0 hs0.le hs1.le hu.le,rs_exp hh0 hs0.le hs1.le hv.le]
  exact Real.exp_le_exp.mpr (logrs_anti cv hh hs0 hs1 hu hv huv)

lemma qleft_cont {h u:ℝ} (hh:0<h) (hu:0≤u) :
    ContinuousOn (fun s:ℝ=>q h (s*u)) (Icc 0 1) := by
  apply (q_cont hh).comp (continuousOn_id.mul continuousOn_const)
  intro s hs; exact mul_nonneg hs.1 hu
lemma qright_cont {h u:ℝ} (hh:0<h) (hu:0≤u) :
    ContinuousOn (fun s:ℝ=>q h ((1-s)*u)) (Icc 0 1) := by
  apply (q_cont hh).comp ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
  intro s hs; exact mul_nonneg (sub_nonneg.mpr hs.2) hu
lemma rs_integrable {h u:ℝ} (hh:0<h) (hu:0≤u) : IntervalIntegrable (fun s:ℝ=>rs h s u) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact ((qleft_cont hh hu).mul (qright_cont hh hu)).div_const _
lemma J_integrable {h u:ℝ} (hh:0<h) (hu:0≤u) : IntervalIntegrable (fun s:ℝ=>1-rs h s u) volume 0 1 :=
  intervalIntegrable_const.sub (rs_integrable hh hu)
lemma J_bounds {h u:ℝ} (cv:KernelLogConvex) (hh:1<h) (hu:0≤u) : 0≤J h u ∧ J h u≤1 := by
  have hh0:0<h:=by linarith
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun s hs=>sub_nonneg.mpr (rs_le_one cv hh hs.1 hs.2 hu))
  · calc
      J h u ≤ ∫ s in (0:ℝ)..1, (1:ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (J_integrable hh0 hu) intervalIntegrable_const
          (fun s hs=>sub_le_self _ (rs_nonneg hh0 hs.1 hs.2 hu))
      _ = _ := by simp
lemma J_mono {h:ℝ} (cv:KernelLogConvex) (hh:1<h) : MonotoneOn (J h) (Ici 0) := by
  have hh0:0<h:=by linarith
  intro u hu v hv huv
  exact intervalIntegral.integral_mono_on zero_le_one (J_integrable hh0 hu) (J_integrable hh0 hv)
    (fun s hs=>sub_le_sub_left (rs_anti cv hh hs.1 hs.2 hu hv huv) _)
lemma A_zero (h:ℝ) : A h 0=0 := by simp [A]
lemma A_bounds {h u:ℝ} (cv:KernelLogConvex) (hh:1<h) (hu:0≤u) : 0≤A h u ∧ A h u≤u := by
  have hq := q_pos (show 0<h by linarith) hu
  have hj := J_bounds cv hh hu
  constructor
  · exact mul_nonneg (mul_nonneg hu hq.le) hj.1
  · unfold A
    calc
      _ ≤ u*q h u*1 := mul_le_mul_of_nonneg_left hj.2 (mul_nonneg hu hq.le)
      _ ≤ u*1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (q_le_one hh.le hu) hu
      _ = _ := mul_one _
lemma A_mono {h:ℝ} (cv:KernelLogConvex) (hh:1<h) : MonotoneOn (A h) (Ici 0) := by
  intro u hu v hv huv
  unfold A
  exact mul_le_mul (uq_increasing (show 0<h by linarith) hu hv huv) (J_mono cv hh hu hv huv)
    (J_bounds cv hh hu).1 (mul_nonneg hv (q_pos (by linarith : 0<h) hv).le)

lemma A_identity {h u:ℝ} (hh:0<h) (hu:0≤u) : A h u=u*q h u-convolution (q h) u := by
  unfold A J convolution
  rw [intervalIntegral.integral_sub intervalIntegrable_const (rs_integrable hh hu)]
  have hq := (q_pos hh hu).ne'
  have hi : (∫ s in (0:ℝ)..1, rs h s u) = (∫ s in (0:ℝ)..1, q h (s*u)*q h ((1-s)*u))/q h u := by
    simp only [rs,div_eq_mul_inv,intervalIntegral.integral_mul_const]
  rw [hi,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul,one_mul]
  field_simp [hq]

end
end GammaRatio
