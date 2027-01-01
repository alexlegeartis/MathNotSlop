import VolumeGap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open Set Metric MeasureTheory
open scoped ENNReal symmDiff Pointwise RealInnerProductSpace
namespace Steiner
noncomputable section

def weight {d : ℕ} (x : E d) : ℝ := ‖x‖^2
def outer {d} (K : Body d) : Set (E d) := car K \ car (B d)
def innerPart {d} (K : Body d) : Set (E d) := car (B d) \ car K
lemma weight_integrable {d} (K : Body d) :
    IntegrableOn (weight : E d → ℝ) (car K) volume :=
  (show Continuous (weight : E d → ℝ) from by unfold weight; fun_prop).continuousOn.integrableOn_compact K.isCompact
lemma outer_measurable {d} (K : Body d) : MeasurableSet (outer K) := (measurable_car K).diff (measurable_car _)
lemma innerPart_measurable {d} (K : Body d) : MeasurableSet (innerPart K) := (measurable_car _).diff (measurable_car K)
lemma outer_finite {d} (K : Body d) : volume (outer K) ≠ ∞ := finite_subset (K:=K) sdiff_subset
lemma innerPart_finite {d} (K : Body d) : volume (innerPart K) ≠ ∞ := finite_subset (K:=B d) sdiff_subset
lemma wminus_integrable {d} {K : Body d} {S : Set (E d)} (hS : S ⊆ car K) :
    IntegrableOn (fun x => weight x - 1) S volume :=
  ((weight_integrable K).mono_set hS).sub (integrableOn_const (finite_subset hS))
lemma minusw_integrable {d} {K : Body d} {S : Set (E d)} (hS : S ⊆ car K) :
    IntegrableOn (fun x => 1-weight x) S volume :=
  (integrableOn_const (finite_subset hS)).sub ((weight_integrable K).mono_set hS)

lemma deficit_parts {d} {R : ℝ} {K : Body d} (hK : Good R K) :
    deficit K =
      (∫ x in outer K, weight x - 1 ∂volume) +
      (∫ x in innerPart K, 1-weight x ∂volume) := by
  let T := car K ∩ car (B d)
  have hTm : MeasurableSet T := (measurable_car K).inter (measurable_car _)
  have h1 := setIntegral_sdiff (f:=weight) hTm (weight_integrable K) (show T ⊆ car K from inter_subset_left)
  have h2 := setIntegral_sdiff (f:=weight) hTm (weight_integrable (B d)) (show T ⊆ car (B d) from inter_subset_right)
  have he1 : car K \ T = outer K := by ext x; simp [T,outer]
  have he2 : car (B d) \ T = innerPart K := by ext x; simp [T,innerPart]
  rw [he1] at h1
  rw [he2] at h2
  have hi1 := (weight_integrable K).mono_set (show outer K ⊆ car K from sdiff_subset)
  have hi2 := (weight_integrable (B d)).mono_set (show innerPart K ⊆ car (B d) from sdiff_subset)
  rw [integral_sub hi1 (integrableOn_const (C:=(1:ℝ)) (outer_finite K)),
    integral_sub (integrableOn_const (C:=(1:ℝ)) (innerPart_finite K)) hi2,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  have hev := equal_diff_volume hK.2.1
  change volume.real (outer K) = volume.real (innerPart K) at hev
  change (∫ x in car K, weight x ∂volume) - (∫ x in car (B d), weight x ∂volume) = _
  linarith

lemma outer_nonneg {d} (K : Body d) {x : E d} (hx : x ∈ outer K) : 0 ≤ weight x - 1 := by
  have hh : ¬ ‖x‖ ≤ 1 := by simpa [car_B, mem_closedBall, dist_zero_right] using hx.2
  unfold weight; nlinarith [norm_nonneg x]
lemma inner_nonneg {d} (K : Body d) {x : E d} (hx : x ∈ innerPart K) : 0 ≤ 1-weight x := by
  have hh : ‖x‖ ≤ 1 := by simpa [car_B,mem_closedBall,dist_zero_right] using hx.1
  unfold weight; nlinarith [norm_nonneg x]
lemma deficit_nonneg {d} {R : ℝ} {K : Body d} (hK : Good R K) : 0 ≤ deficit K := by
  rw [deficit_parts hK]
  exact add_nonneg (setIntegral_nonneg (outer_measurable K) (fun _ hx => outer_nonneg K hx))
    (setIntegral_nonneg (innerPart_measurable K) (fun _ hx => inner_nonneg K hx))

lemma deficit_le_gap {d} {R : ℝ} (hR : 1 ≤ R) {K : Body d} (hK : Good R K) :
    deficit K ≤ R^2*gap K (B d) := by
  have h1 := setIntegral_mono_on
    (wminus_integrable (K:=K) (S:=outer K) sdiff_subset)
    (integrableOn_const (C:=R^2) (outer_finite K)) (outer_measurable K) (fun x hx => by
      unfold weight; nlinarith [norm_bound hK hx.1,norm_nonneg x])
  have h2 := setIntegral_mono_on
    (minusw_integrable (K:=B d) (S:=innerPart K) sdiff_subset)
    (integrableOn_const (C:=R^2) (innerPart_finite K)) (innerPart_measurable K)
    (fun x _ => by unfold weight; nlinarith [sq_nonneg ‖x‖])
  rw [setIntegral_const,smul_eq_mul] at h1 h2
  rw [deficit_parts hK, gap_eq_twice hK.2.1]
  have he := equal_diff_volume hK.2.1
  change volume.real (outer K) = volume.real (innerPart K) at he
  change _ ≤ R^2*(2*volume.real (outer K))
  rw [← he] at h2
  linarith

lemma pow_shell (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t)^d-1 ≤ ((2:ℝ)^d-1)*t := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (show 0≤1+t by linarith)
    have hpow : 0≤(2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    have hmul2 := mul_le_mul_of_nonneg_left (show 1+t≤2 by linarith)
      (mul_nonneg hpow ht)
    nlinarith

lemma ball_vol {d} (r : ℝ) (hr : 0≤r) :
    vol (closedBall (0:E d) r) = r^d*κ d := by
  unfold κ vol
  rw [car_B,Measure.real,Measure.addHaar_closedBall' volume _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _),finrank_euclideanSpace_fin]
  rfl

def shellConst (d : ℕ) : ℝ := κ d * 2^d
lemma shellConst_pos (d : ℕ) : 0 < shellConst d := by unfold shellConst; exact mul_pos (κ_pos d) (by positivity)
lemma κ_le_shellConst (d : ℕ) : κ d ≤ shellConst d := by
  unfold shellConst
  exact le_mul_of_one_le_right (κ_pos d).le (one_le_pow₀ (by norm_num))

lemma shell_bound {d} {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    vol (closedBall (0:E d) (1+t) \ car (B d)) ≤ shellConst d * t := by
  unfold vol
  rw [measureReal_sdiff (by rw [car_B]; exact closedBall_subset_closedBall (by linarith))
    (measurable_car _) (isCompact_closedBall (0:E d) (1+t)).measure_lt_top.ne]
  change vol (closedBall (0:E d) (1+t))-κ d≤_
  rw [ball_vol (1+t) (by linarith),shellConst]
  have h := mul_le_mul_of_nonneg_right (pow_shell d ht ht1) (κ_pos d).le
  nlinarith [mul_nonneg (κ_pos d).le ht]

lemma outer_vol_le {d} {R : ℝ} {K : Body d} (hK : Good R K) :
    vol (outer K) ≤ κ d := by
  rw [← hK.2.1]
  exact measureReal_mono (show outer K ⊆ car K from sdiff_subset) (finite_car K)

theorem deficit_lower_mass {d} {R : ℝ} {K : Body d} (hK : Good R K) :
    vol (outer K)^2/(4*shellConst d) ≤ deficit K := by
  let v := vol (outer K)
  let t := v/(2*shellConst d)
  have hv : 0≤v := measureReal_nonneg
  have hD := shellConst_pos d
  have ht : 0≤t := by dsimp [t]; positivity
  have ht1 : t≤1 := (div_le_iff₀ (by positivity : 0<2*shellConst d)).2
    (by linarith [outer_vol_le hK, κ_le_shellConst d])
  let A := outer K \ closedBall (0:E d) (1+t)
  let S := closedBall (0:E d) (1+t) \ car (B d)
  have hA : MeasurableSet A := (outer_measurable K).diff isClosed_closedBall.measurableSet
  have hAsub : A ⊆ outer K := sdiff_subset
  have hAfinite := finite_subset (hAsub.trans (show outer K ⊆ car K from sdiff_subset))
  have hs : outer K ⊆ A ∪ S := by
    intro x hx
    by_cases h : x ∈ closedBall (0:E d) (1+t)
    · exact Or.inr ⟨h,hx.2⟩
    · exact Or.inl ⟨hx,h⟩
  have hsum : v ≤ vol A + vol S := by
    exact (measureReal_mono hs (measure_union_lt_top hAfinite.lt_top
      ((isCompact_closedBall (0:E d) (1+t)).measure_lt_top.trans_le' (measure_mono (show S ⊆ _ from sdiff_subset)))).ne).trans
      (measureReal_union_le _ _)
  have hS : vol S≤shellConst d*t := shell_bound ht ht1
  have hmono := setIntegral_mono_on (integrableOn_const (C:=t) hAfinite)
    (wminus_integrable (K:=K) (hAsub.trans (show outer K ⊆ car K from sdiff_subset))) hA
    (fun x hx=>by
      have hh : ¬ ‖x‖≤1+t := by simpa [mem_closedBall,dist_zero_right] using hx.2
      unfold weight
      nlinarith [norm_nonneg x])
  rw [setIntegral_const,smul_eq_mul] at hmono
  have hmono2 := setIntegral_mono_set
    (wminus_integrable (K:=K) (S:=outer K) sdiff_subset)
    (by apply (ae_restrict_iff' (outer_measurable K)).2
        exact Filter.Eventually.of_forall (fun x hx => outer_nonneg K hx))
    (Filter.Eventually.of_forall fun x hx => hAsub hx)
  have hlast : (∫ x in outer K, weight x-1 ∂volume) ≤ deficit K := by
    rw [deficit_parts hK]
    exact le_add_of_nonneg_right (setIntegral_nonneg (innerPart_measurable K) (fun _ hx => inner_nonneg K hx))
  have h := (hmono.trans hmono2).trans hlast
  change vol A*t ≤ deficit K at h
  have he : shellConst d*t = v/2 := by dsimp [t]; field_simp
  have hbound : v/2 ≤ vol A := by linarith
  have hh := mul_le_mul_of_nonneg_right hbound ht
  have hh' : v/2*t = v^2/(4*shellConst d) := by dsimp [t]; ring
  exact hh'.symm ▸ hh.trans h

end
end Steiner
