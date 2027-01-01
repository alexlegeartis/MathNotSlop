import Far
open Set Filter Topology
namespace KMW
noncomputable section

def nearC (L : ℝ) := 6+6*K^2+4*(B L)^2+24*B L
def farC : ℝ := 40*K+136*K^2
def C0 (L : ℝ) := nearC L + farC + 6*(1+K)+4*K
lemma nearC_nonneg {L : ℝ} (hL : 0<L) : 0≤nearC L := by unfold nearC; positivity [Kpos,Bpos hL]
lemma farC_nonneg : 0≤farC := by unfold farC; positivity [Kpos]
lemma C0_nonneg {L : ℝ} (hL : 0<L) : 0≤C0 L := by unfold C0; positivity [nearC_nonneg hL,farC_nonneg,Kpos]
lemma C0_ge_near {L : ℝ} : nearC L≤C0 L := by unfold C0; linarith [farC_nonneg,Kpos]
lemma C0_ge_far {L : ℝ} (hL : 0<L) : farC≤C0 L := by unfold C0; linarith [nearC_nonneg hL,Kpos]

def HB (f : ℂ→ℂ) (C : ℝ) : Prop :=
  (∀ z∈disk,‖f z‖≤C) ∧ (∀ z∈disk,∀ w∈disk,‖f z-f w‖≤C*‖z-w‖^β)

lemma HB.mono {f : ℂ→ℂ} {C E : ℝ} (h : HB f C) (he : C≤E) : HB f E :=
  ⟨fun z hz=>(h.1 z hz).trans he,fun z hz w hw=>(h.2 z hz w hw).trans (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (norm_nonneg _) _))⟩
lemma HB.nonneg {f : ℂ→ℂ} {C : ℝ} (h : HB f C) : 0≤C :=
  (norm_nonneg _).trans (h.1 0 (by simp [disk]))
lemma HB.add {f q : ℂ→ℂ} {C E : ℝ} (hf : HB f C) (hq : HB q E) :
    HB (fun z=>f z+q z) (C+E) := by
  refine ⟨fun z hz=>(norm_add_le _ _).trans (add_le_add (hf.1 z hz) (hq.1 z hz)),?_⟩
  intro z hz w hw
  rw [show f z+q z-(f w+q w)=(f z-f w)+(q z-q w) by ring,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 z hz w hw) (hq.2 z hz w hw))
lemma HB.smul {f : ℂ→ℂ} {C : ℝ} (hf : HB f C) (s : ℂ) :
    HB (fun z=>s*f z) (‖s‖*C) := by
  refine ⟨fun z hz=>by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.1 z hz) (norm_nonneg _),?_⟩
  intro z hz w hw
  rw [←mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 z hz w hw) (norm_nonneg _)
lemma HB.mul {f q : ℂ→ℂ} {C E : ℝ} (hf : HB f C) (hq : HB q E) :
    HB (fun z=>f z*q z) (2*C*E) := by
  refine ⟨?_,?_⟩
  · intro z hz
    rw [norm_mul]
    exact (mul_le_mul (hf.1 z hz) (hq.1 z hz) (norm_nonneg _) hf.nonneg).trans (by nlinarith [mul_nonneg hf.nonneg hq.nonneg])
  · intro z hz w hw
    rw [show f z*q z-f w*q w=f z*(q z-q w)+(f z-f w)*q w by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    calc
      _ ≤ C*(E*‖z-w‖^β)+(C*‖z-w‖^β)*E := add_le_add
        (mul_le_mul (hf.1 z hz) (hq.2 z hz w hw) (norm_nonneg _) hf.nonneg)
        (mul_le_mul (hf.2 z hz w hw) (hq.1 w hw) (norm_nonneg _) (mul_nonneg hf.nonneg (Real.rpow_nonneg (norm_nonneg _) _)))
      _ = _ := by ring
lemma idHB : HB id 2 := by
  refine ⟨fun z hz=>by change ‖z‖≤2; have h:‖z‖≤1:=hz; linarith,?_⟩
  intro z hz w hw
  change ‖z-w‖≤2*‖z-w‖^β
  exact linear_global (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [(show ‖z‖≤1 from hz),(show ‖w‖≤1 from hw)]))

variable {δ L : ℝ} (D : RegularMeasure δ L) (hδ : 0<δ) (hδ1 : δ≤1) (hL : 0<L)

include hδ hδ1 hL in
lemma d_amp {z : ℂ} (hz : z∈disk) : ‖d D z‖≤C0 L*c δ*‖xarg z‖^β := by
  by_cases hn : ‖xarg z‖≤3*δ
  · have hlin := linear_small hδ hδ1 (norm_nonneg (xarg z)) (by linarith : ‖xarg z‖≤6*δ)
    have H := (norm_sub_le (xarg z) (v D z)).trans (add_le_add_right (v_x_bound D hδ hz) _)
    rw [←d_eq_x_sub_v] at H
    have H' := mul_le_mul_of_nonneg_left hlin (by positivity [Kpos] : 0≤1+K)
    have HC : 6*(1+K)≤C0 L := by unfold C0; linarith [nearC_nonneg hL,farC_nonneg,Kpos]
    have H'' := mul_le_mul_of_nonneg_right HC (by positivity [cpos hδ] : 0≤c δ*‖xarg z‖^β)
    nlinarith
  · have H := far_amp D hδ hz (by linarith : 2*δ≤‖xarg z‖)
    have hh := linear_global (norm_nonneg (xarg z)) (xarg_norm_le z hz)
    have H' := mul_le_mul_of_nonneg_left hh (by positivity [Kpos,cpos hδ] : 0≤2*K*c δ)
    have HC : 4*K≤C0 L := by unfold C0; linarith [nearC_nonneg hL,farC_nonneg,Kpos]
    have H'' := mul_le_mul_of_nonneg_right HC (by positivity [cpos hδ] : 0≤c δ*‖xarg z‖^β)
    nlinarith

include hδ hδ1 hL in
theorem d_holder {z w : ℂ} (hz : z∈disk) (hw : w∈disk) :
    ‖d D z-d D w‖≤6*C0 L*c δ*‖z-w‖^β := by
  have hh : 0≤c δ*‖z-w‖^β := by positivity [cpos hδ]
  have enlarge (t : ℝ) (ht : t≤C0 L) : t*c δ*‖z-w‖^β≤6*C0 L*c δ*‖z-w‖^β := by
    have H := mul_le_mul_of_nonneg_right ht hh
    nlinarith [mul_nonneg (C0_nonneg hL) hh]
  by_cases hn : ‖xarg z‖≤3*δ ∧ ‖xarg w‖≤3*δ
  · have H := near_holder D hδ hL hδ1 hz hw (by simpa [xarg,norm_sub_rev] using hn.1) (by simpa [xarg,norm_sub_rev] using hn.2)
    exact H.trans (enlarge (nearC L) C0_ge_near)
  by_cases hf : 2*δ≤‖xarg z‖ ∧ 2*δ≤‖xarg w‖
  · exact (far_holder D hδ hz hw hf.1 hf.2).trans (enlarge farC (C0_ge_far hL))
  have hztri : ‖xarg z‖≤‖xarg w‖+‖z-w‖ := by
    have H:=norm_sub_le (xarg z-xarg w) (-xarg w)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,xarg_gap] at H
    linarith
  have hwtri : ‖xarg w‖≤‖xarg z‖+‖z-w‖ := by
    have H:=norm_sub_le (xarg w-xarg z) (-xarg z)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,xarg_gap,norm_sub_rev] at H
    linarith
  have hc : ‖xarg z‖≤3*‖z-w‖ ∧ ‖xarg w‖≤3*‖z-w‖ := by
    push Not at hn hf
    by_cases h : ‖xarg z‖≤3*δ
    · have h' := hn h
      have l : ‖xarg z‖<2*δ := by by_contra! h''; linarith [hf h'']
      constructor <;> linarith
    · have h' := hf (by linarith)
      constructor <;> linarith
  have est (u : ℂ) (hu : u∈disk) (hh : ‖xarg u‖≤3*‖z-w‖) : ‖d D u‖≤3*C0 L*c δ*‖z-w‖^β := by
    apply (d_amp D hδ hδ1 hL hu).trans
    have H:=Real.rpow_le_rpow (norm_nonneg _) hh βpos.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (norm_nonneg _)] at H
    have H3 : (3:ℝ)^β≤3 := rpow_small_const (by norm_num) (by norm_num [β])
    have H' := H.trans (mul_le_mul_of_nonneg_right H3 (Real.rpow_nonneg (norm_nonneg _) _))
    have Q := mul_le_mul_of_nonneg_left H' (mul_nonneg (C0_nonneg hL) (cpos hδ).le)
    nlinarith
  exact (norm_sub_le _ _).trans (by linarith [est z hz hc.1,est w hw hc.2])

include hδ hδ1 hL in
theorem d_HB : HB (d D) (6*C0 L*c δ) := by
  refine ⟨?_,fun z hz w hw=>d_holder D hδ hδ1 hL hz hw⟩
  intro z hz
  have H := d_amp D hδ hδ1 hL hz
  have h2 := (Real.rpow_le_rpow (norm_nonneg (xarg z)) (xarg_norm_le z hz) βpos.le).trans (rpow_small_const (by norm_num) (by norm_num [β]))
  have H' := mul_le_mul_of_nonneg_left h2 (mul_nonneg (C0_nonneg hL) (cpos hδ).le)
  nlinarith [mul_nonneg (C0_nonneg hL) (cpos hδ).le]
end
end KMW
