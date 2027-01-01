import KernelMeasure
open scoped ENNReal
open Set Filter MeasureTheory Topology
namespace KMW
noncomputable section
open Classical

-- VI-2242 elementary sector bound (checked here).
lemma sector_sum {x y : ℂ} (hx : 0≤x.re) (hy : κ*‖y‖≤y.re) :
    κ*(‖x‖+‖y‖)≤(κ+2)*‖x+y‖ := by
  have h : κ*‖y‖≤‖x+y‖ := calc
    _ ≤ (x+y).re := by rw [Complex.add_re]; linarith
    _ ≤ _ := Complex.re_le_norm _
  have g : ‖x‖≤‖x+y‖+‖y‖ := by simpa using norm_sub_le (x+y) y
  linarith [mul_le_mul_of_nonneg_left g κpos.le]

def K : ℝ := (κ+2)/κ
lemma Kpos : 0<K := div_pos (by linarith [κpos]) κpos
lemma Kone : 1≤K := (le_div_iff₀ κpos).mpr (by linarith)
def c (δ : ℝ) : ℝ := δ^α
lemma cpos {δ : ℝ} (hδ : 0<δ) : 0<c δ := Real.rpow_pos_of_pos hδ _
def xarg (z : ℂ) : ℂ := 1-z
lemma xarg_re (z : ℂ) (hz : z∈disk) : 0≤(xarg z).re := by
  change 0≤1-z.re
  have H := Complex.re_le_norm z
  change ‖z‖≤1 at hz
  linarith
lemma xarg_norm_le (z : ℂ) (hz : z∈disk) : ‖xarg z‖≤2 := by
  unfold xarg; exact (norm_sub_le _ _).trans (by have h : ‖z‖≤1 := hz; simp; linarith)
lemma xarg_gap (z w : ℂ) : ‖xarg z-xarg w‖=‖z-w‖ := by
  rw [show xarg z-xarg w= -(z-w) by unfold xarg; ring,norm_neg]

variable {δ L : ℝ} (D : RegularMeasure δ L)
def A (z : ℂ) : ℂ := (c δ:ℂ)*H D.μ z
def M (z : ℂ) : ℂ := A D z*xarg z
def den (z : ℂ) : ℂ := 2+M D z
def v (z : ℂ) : ℂ := if z∈D.E then 0 else 2*xarg z/den D z
def g (z : ℂ) := 1-v D z
def d (z : ℂ) := g D z-z

lemma A_sector (hδ : 0<δ) {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) :
    κ*‖A D z‖≤(A D z).re := by
  unfold A
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (cpos hδ).le,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have H := mul_le_mul_of_nonneg_left (H_sector D hz hzE) (cpos hδ).le
  simpa [mul_assoc,mul_left_comm,mul_comm] using H

lemma denom_bound (hδ : 0<δ) {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) :
    2+‖M D z‖≤K*‖den D z‖ := by
  by_cases hx : xarg z=0
  · simp [M,den,hx]; linarith [Kone]
  · have Hpos : 0≤(2/xarg z : ℂ).re := by
      rw [Complex.div_re]
      norm_num
      exact div_nonneg (mul_nonneg (by norm_num) (xarg_re z hz)) (Complex.normSq_nonneg _)
    have H := sector_sum Hpos (A_sector D hδ hz hzE)
    have hmul := mul_le_mul_of_nonneg_right H (norm_nonneg (xarg z))
    have he : (2/xarg z+A D z)*xarg z=den D z := by unfold den M; field_simp
    have H1 : (‖(2/xarg z:ℂ)‖+‖A D z‖)*‖xarg z‖=2+‖M D z‖ := by
      rw [add_mul,←norm_mul,←norm_mul,div_mul_cancel₀ _ hx]
      norm_num [M]
    have H2 : ‖(2/xarg z:ℂ)+A D z‖*‖xarg z‖=‖den D z‖ := by rw [←norm_mul,he]
    rw [mul_assoc,mul_assoc (κ+2),H1,H2] at hmul
    unfold K
    rw [div_mul_eq_mul_div,le_div_iff₀ κpos]
    nlinarith
lemma den_nonzero (hδ : 0<δ) {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) : den D z≠0 := by
  intro he
  have H := denom_bound D hδ hz hzE
  rw [he,norm_zero,mul_zero] at H
  linarith [norm_nonneg (M D z)]
lemma den_inv_bound (hδ : 0<δ) {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) : 2≤K*‖den D z‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (denom_bound D hδ hz hzE)
lemma den_M_bound (hδ : 0<δ) {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) : ‖M D z‖≤K*‖den D z‖ :=
  (le_add_of_nonneg_left (by norm_num)).trans (denom_bound D hδ hz hzE)

lemma v_x_bound (hδ : 0<δ) {z : ℂ} (hz : z∈disk) : ‖v D z‖≤K*‖xarg z‖ := by
  classical
  by_cases hzE : z∈D.E
  · simp [v,hzE,mul_nonneg Kpos.le (norm_nonneg _)]
  · rw [v,if_neg hzE,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,div_le_iff₀ (norm_pos_iff.mpr (den_nonzero D hδ hz hzE))]
    nlinarith [mul_le_mul_of_nonneg_right (den_inv_bound D hδ hz hzE) (norm_nonneg (xarg z))]

lemma v_H_bound (hδ : 0<δ) {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) :
    ‖A D z‖*‖v D z‖≤2*K := by
  rw [v,if_neg hzE,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  rw [←mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr (den_nonzero D hδ hz hzE))]
  have H := den_M_bound D hδ hz hzE
  rw [M,norm_mul] at H
  linarith
lemma A_lower (hδ : 0<δ) (hL : 0<L) {z : ℂ} (hz : z∈disk) (hzE : z∉D.E) (hr : rad D z≤4*δ) :
    lowerK L*(rad D z)^(-νexp)≤‖A D z‖ := by
  have h := H_lower D hδ hL hz hzE hr
  have hg := mul_le_mul_of_nonneg_left h (cpos hδ).le
  unfold A
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (cpos hδ).le]
  have he : c δ*(lowerK L*δ^(-α)*(rad D z)^(-νexp))=lowerK L*(rad D z)^(-νexp) := by
    unfold c
    calc
      _ = lowerK L*(δ^α*δ^(-α))*(rad D z)^(-νexp) := by ring
      _ = _ := by rw [←Real.rpow_add hδ,add_neg_cancel,Real.rpow_zero,mul_one]
  rw [he] at hg
  exact hg
lemma v_rad_bound (hδ : 0<δ) (hL : 0<L) {z : ℂ} (hz : z∈disk) (hr : rad D z≤4*δ) :
    ‖v D z‖≤(2*K/lowerK L)*(rad D z)^νexp := by
  classical
  by_cases hzE : z∈D.E
  · rw [v,if_pos hzE,norm_zero]
    exact mul_nonneg (div_nonneg (by positivity [Kpos]) (lowerK_pos hL).le) (Real.rpow_nonneg (rad_nonneg D z) _)
  · have hrp := rad_pos D hzE
    have H := (mul_le_mul_of_nonneg_right (A_lower D hδ hL hz hzE hr) (norm_nonneg (v D z))).trans (v_H_bound D hδ hz hzE)
    have he : (rad D z)^(-νexp)*((rad D z)^νexp)=1 := by rw [←Real.rpow_add hrp,neg_add_cancel,Real.rpow_zero]
    calc
      ‖v D z‖ = (lowerK L*(rad D z)^(-νexp)*‖v D z‖)*((rad D z)^νexp/lowerK L) := by
        field_simp [(lowerK_pos hL).ne']; rw [mul_assoc,he,mul_one]
      _ ≤ (2*K)*((rad D z)^νexp/lowerK L) := mul_le_mul_of_nonneg_right H (by positivity [lowerK_pos hL])
      _ = _ := by ring

-- III-2246 draft algebraic identities, tested here.
lemma v_variation {x y p q : ℂ} (hx : 2+p*x≠0) (hy : 2+q*y≠0) :
    2*x/(2+p*x)-2*y/(2+q*y)=(4*(x-y)+2*x*y*(q-p))/((2+p*x)*(2+q*y)) := by rw [div_sub_div _ _ hx hy]; congr 1; ring
lemma cayley_disk {x p : ℂ} (hx : ‖1-x‖≤1) (hp : 0≤p.re) (hn : 2+p*x≠0) :
    ‖1-2*x/(2+p*x)‖≤1 := by
  conv_lhs => arg 1; lhs; rw [←div_self hn]
  rw [←sub_div,norm_div,div_le_one (norm_pos_iff.mpr hn)]
  have hs : ‖1-x‖^2≤1 := pow_le_one₀ (norm_nonneg _) hx
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hs
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im] at hs ⊢
  nlinarith [mul_nonneg hp (sq_nonneg x.re),mul_nonneg hp (sq_nonneg x.im)]

theorem g_disk (hδ : 0<δ) {z : ℂ} (hz : z∈disk) : g D z∈disk := by
  classical
  unfold g v disk
  by_cases hzE : z∈D.E
  · simp [hzE]
  · rw [if_neg hzE]
    exact cayley_disk (by unfold xarg; simpa using (show ‖z‖≤1 from hz)) ((mul_nonneg κpos.le (norm_nonneg _)).trans (A_sector D hδ hz hzE)) (den_nonzero D hδ hz hzE)
lemma g_peaks {z : ℂ} (hz : z∈D.E) : g D z=1 := by classical simp [g,v,hz]
lemma g_one : g D 1=1 := by classical by_cases h : (1:ℂ)∈D.E <;> simp [g,v,h,xarg]

lemma zero_out : (0:ℂ)∉D.E := by intro h; have H:=D.sphere 0 h; simp at H
lemma H_zero : H D.μ 0=1 := by
  letI := D.prob
  unfold H
  simp [kernel,warg,powker]
lemma g_zero (hδ : 0<δ) : g D 0=(c δ:ℂ)/(2+c δ) := by
  classical
  rw [g,v,if_neg (zero_out D)]
  simp [den,M,A,xarg,H_zero]
  have hn : (2:ℂ)+c δ≠0 := by intro h; have hr:=congrArg Complex.re h; norm_num at hr; linarith [cpos hδ]
  field_simp [hn]; ring
lemma g_analytic (hδ : 0<δ) (prior : CauchyAnalyticInput) : DifferentiableOn ℂ (g D) odisk := by
  letI := D.prob
  have H := prior D.μ
  have hA : DifferentiableOn ℂ (A D) odisk := (differentiableOn_const _).mul H
  have hx : DifferentiableOn ℂ xarg odisk := (differentiableOn_const _).sub differentiableOn_id
  have hden : DifferentiableOn ℂ (den D) odisk := (differentiableOn_const _).add (hA.mul hx)
  have he : ∀ z∈odisk,z∉D.E := by intro z hz hE; have H:=D.sphere z hE; change ‖z‖<1 at hz; linarith
  apply ((differentiableOn_const (1:ℂ)).sub (((differentiableOn_const (2:ℂ)).mul hx).div hden (fun z hz=> den_nonzero D hδ (odisk_to_disk hz) (he z hz)))).congr
  intro z hz
  simp [g,v,he z hz]
end
end KMW
