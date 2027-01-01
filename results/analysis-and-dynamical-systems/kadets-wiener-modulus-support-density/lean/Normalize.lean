import Holder
open Set Filter Topology
namespace KMW
noncomputable section

def tval (δ : ℝ) := c δ/(2+c δ)
def mob (t : ℝ) (u : ℂ) := (u-t)/(1-(t:ℂ)*u)
def corr (t : ℝ) (u : ℂ) := mob t u-u
lemma mob_den {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) {u : ℂ} (hu : ‖u‖≤1) :
    1/2≤‖1-(t:ℂ)*u‖ := by
  have H := norm_sub_le (1-(t:ℂ)*u) (-(t:ℂ)*u)
  rw [show 1-(t:ℂ)*u-(-(t:ℂ)*u)=1 by ring,norm_one,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht] at H
  nlinarith [mul_le_mul_of_nonneg_left hu ht]
lemma mob_ne {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) {u : ℂ} (hu : ‖u‖≤1) : 1-(t:ℂ)*u≠0 := by
  have H:=mob_den ht ht' hu
  intro he; rw [he,norm_zero] at H; linarith
lemma mob_disk {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) {u : ℂ} (hu : ‖u‖≤1) : ‖mob t u‖≤1 := by
  unfold mob
  rw [norm_div,div_le_one (norm_pos_iff.mpr (mob_ne ht ht' hu))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have H : 0≤(1-t^2)*(1-‖u‖^2) := mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg u])
  rw [←Complex.normSq_eq_norm_sq] at H
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at H ⊢
  nlinarith
lemma mob_one {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) : mob t 1=1 := by
  unfold mob
  rw [mul_one,div_self (by simpa using mob_ne ht ht' (by simp : ‖(1:ℂ)‖≤1))]
lemma mob_self {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) : mob t t=0 := by simp [mob]
lemma corr_eq {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) {u : ℂ} (hu : ‖u‖≤1) :
    corr t u=(t:ℂ)*(u^2-1)/(1-(t:ℂ)*u) := by
  unfold corr mob
  rw [div_sub' (mob_ne ht ht' hu)]
  congr 1
  ring
lemma den_inv {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) {u : ℂ} (hu : ‖u‖≤1) :
    ‖1-(t:ℂ)*u‖⁻¹≤2 := by
  have hp := norm_pos_iff.mpr (mob_ne ht ht' hu)
  exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith [mob_den ht ht' hu])
lemma corr_amp {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) {u : ℂ} (hu : ‖u‖≤1) :
    ‖corr t u‖≤4*t := by
  have h : ‖u^2-1‖≤2 := (norm_sub_le _ _).trans (by rw [norm_pow,norm_one]; nlinarith [norm_nonneg u])
  rw [corr_eq ht ht' hu,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht,div_eq_mul_inv]
  calc
    _ ≤ (t*2)*2 := mul_le_mul (mul_le_mul_of_nonneg_left h ht) (den_inv ht ht' hu) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ = _ := by ring
lemma sq_gap {u w : ℂ} (hu : ‖u‖≤1) (hw : ‖w‖≤1) : ‖u^2-w^2‖≤2*‖u-w‖ := by
  rw [show u^2-w^2=(u+w)*(u-w) by ring,norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
lemma corr_gap {t : ℝ} (ht : 0≤t) (ht' : t≤1/2) {u w : ℂ} (hu : ‖u‖≤1) (hw : ‖w‖≤1) :
    ‖corr t u-corr t w‖≤8*t*‖u-w‖ := by
  let a := 1-(t:ℂ)*u
  let b := 1-(t:ℂ)*w
  have ha : a≠0 := mob_ne ht ht' hu
  have hb : b≠0 := mob_ne ht ht' hw
  have hia : ‖a‖⁻¹≤2 := den_inv ht ht' hu
  have hib : ‖b‖⁻¹≤2 := den_inv ht ht' hw
  have He : (t:ℂ)*(u^2-1)/a-(t:ℂ)*(w^2-1)/b=
    (t:ℂ)*(u^2-w^2)/a+(t:ℂ)^2*(w^2-1)*(u-w)/(a*b) := by
    dsimp [a,b]
    field_simp [mob_ne ht ht' hu,mob_ne ht ht' hw]
    ring
  have h1 : ‖(t:ℂ)*(u^2-w^2)/a‖≤4*t*‖u-w‖ := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht,div_eq_mul_inv]
    calc
      _ ≤ (t*(2*‖u-w‖))*2 := mul_le_mul (mul_le_mul_of_nonneg_left (sq_gap hu hw) ht) hia (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have hw2 : ‖w^2-1‖≤2 := (norm_sub_le _ _).trans (by rw [norm_pow,norm_one]; nlinarith [norm_nonneg w])
  have h2 : ‖(t:ℂ)^2*(w^2-1)*(u-w)/(a*b)‖≤8*t^2*‖u-w‖ := by
    rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht,norm_mul,div_eq_mul_inv,mul_inv]
    calc
      _ ≤ (t^2*2*‖u-w‖)*(2*2) := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)) (norm_nonneg _))
        (mul_le_mul hia hib (inv_nonneg.mpr (norm_nonneg _)) (by norm_num))
        (inv_nonneg.mpr (norm_nonneg _) |> fun h=>mul_nonneg h (inv_nonneg.mpr (norm_nonneg _)))
        (by positivity)
      _ = _ := by ring
  rw [corr_eq ht ht' hu,corr_eq ht ht' hw]
  change ‖(t:ℂ)*(u^2-1)/a-(t:ℂ)*(w^2-1)/b‖≤_
  rw [He]
  have H := (norm_add_le _ _).trans (add_le_add h1 h2)
  have HH := mul_le_mul_of_nonneg_right (show 8*t^2≤4*t by nlinarith) (norm_nonneg (u-w))
  linarith

variable {δ L : ℝ} (D : RegularMeasure δ L) (hδ : 0<δ) (hδ1 : δ≤1) (hL : 0<L)
def G := fun z=>mob (tval δ) (g D z)
lemma cle1 (hδ : 0<δ) (hδ1 : δ≤1) : c δ≤1 := Real.rpow_le_one hδ.le hδ1 αpos.le
lemma tnonneg (hδ : 0<δ) : 0≤tval δ := by unfold tval; positivity [cpos hδ]
lemma tsmall (hδ : 0<δ) : tval δ≤c δ/2 := by
  unfold tval
  apply (div_le_div_iff_of_pos_left (cpos hδ) (by positivity [cpos hδ]) (by norm_num)).mpr
  linarith [cpos hδ]
lemma thalf (hδ : 0<δ) (hδ1 : δ≤1) : tval δ≤1/2 := by linarith [tsmall hδ,cle1 hδ hδ1]
include hδ hδ1 in
lemma G_disk {z : ℂ} (hz : z∈disk) : G D z∈disk := mob_disk (tnonneg hδ) (thalf hδ hδ1) (g_disk D hδ hz)
include hδ hδ1 in
lemma G_peak {z : ℂ} (hz : z∈D.E) : G D z=1 := by rw [G,g_peaks D hz]; exact mob_one (tnonneg hδ) (thalf hδ hδ1)
include hδ hδ1 in
lemma G_zero : G D 0=0 := by
  rw [G,g_zero D hδ]
  have H : (c δ:ℂ)/(2+c δ)=↑(tval δ) := by push_cast [tval]; rfl
  rw [H]; exact mob_self (tnonneg hδ) (thalf hδ hδ1)
include hδ hδ1 in
lemma G_analytic (prior : CauchyAnalyticInput) : DifferentiableOn ℂ (G D) odisk :=
  ((g_analytic D hδ prior).sub (differentiableOn_const _)).div
    ((differentiableOn_const (1:ℂ)).sub ((differentiableOn_const _).mul (g_analytic D hδ prior)))
    (fun z hz=>mob_ne (tnonneg hδ) (thalf hδ hδ1) (g_disk D hδ (odisk_to_disk hz)))

def C1 (L : ℝ) := 6*C0 L+4*(2+6*C0 L)+2
lemma C1_pos (hL : 0<L) : 0<C1 L := by unfold C1; linarith [C0_nonneg hL]
include hδ hδ1 hL in
theorem G_small : HB (fun z=>G D z-z) (C1 L*c δ) := by
  have H := d_HB D hδ hδ1 hL
  have Hg : HB (g D) (2+6*C0 L) := by
    have hh := idHB.add H
    have he : (fun z=>id z+d D z)=g D := by funext z; unfold d; simp
    rw [he] at hh
    apply hh.mono
    nlinarith [mul_le_mul_of_nonneg_left (cle1 hδ hδ1) (by positivity [C0_nonneg hL] : 0≤6*C0 L)]
  have HC : HB (fun z=>corr (tval δ) (g D z)) ((4*(2+6*C0 L)+2)*c δ) := by
    refine ⟨?_,?_⟩
    · intro z hz
      have hh := corr_amp (tnonneg hδ) (thalf hδ hδ1) (g_disk D hδ hz)
      change ‖corr (tval δ) (g D z)‖≤_
      nlinarith [tsmall hδ,mul_nonneg (C0_nonneg hL) (cpos hδ).le,cpos hδ]
    · intro z hz w hw
      have hh := corr_gap (tnonneg hδ) (thalf hδ hδ1) (g_disk D hδ hz) (g_disk D hδ hw)
      have h2 := Hg.2 z hz w hw
      have hp := Real.rpow_nonneg (norm_nonneg (z-w)) β
      have hh2 := mul_le_mul_of_nonneg_left h2 (by positivity [tnonneg hδ] : 0≤8*tval δ)
      have hh3 := mul_le_mul_of_nonneg_right (tsmall hδ) (by positivity [C0_nonneg hL] : 0≤8*(2+6*C0 L)*‖z-w‖^β)
      nlinarith [mul_nonneg (cpos hδ).le hp]
  have HH := H.add HC
  have he : (fun z=>d D z+corr (tval δ) (g D z))=(fun z=>G D z-z) := by funext z; unfold d corr G; ring
  rw [he] at HH
  convert HH using 1 <;> unfold C1 <;> ring
end
end KMW
