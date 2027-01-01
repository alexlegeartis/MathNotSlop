import AreaLaw
import EnergyMix
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Baratchart
noncomputable section

def low (n : ℕ) : ℝ := if n=2 then Real.log (64/5) else (64:ℝ)^(n-2)-(5:ℝ)^(n-2)
def high (n : ℕ) : ℝ := if n=2 then Real.log 8 else (4:ℝ)^(n-2)
lemma high_nonneg (n : ℕ) : 0≤high n := by unfold high; split <;> positivity
lemma low_gt_high {n : ℕ} (hn : 2≤n) : high n<low n := by
  by_cases h : n=2
  · simp only [high,low,h,if_true]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · simp only [high,low,h,if_false]
    let k := n-2
    have hk : 1≤k := by omega
    have ht : (2:ℝ)≤2^k := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk
    have h5 : 2*(5:ℝ)^k≤64^k := calc
      _ ≤ 2^k*5^k := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (2*5:ℝ)^k := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h4 : 2*(4:ℝ)^k<64^k := calc
      _ ≤ 2^k*4^k := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (2*4:ℝ)^k := by rw [mul_pow]
      _ < _ := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    change (4:ℝ)^k<64^k-5^k
    linarith
lemma G_low {n : ℕ} (hn : 2≤n) {x y : E n} (hx : x∈A n) (hy : y∈A n) :
    ENNReal.ofReal (low n)≤G n x y := by
  by_cases he : x=y
  · simp [G,he]
  · have hd : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hK := scalar_anti n hd (A_diam hx hy)
    have hH := (H_bounds_A hn (A_inside hn hx) hy).2
    rw [G,if_neg he]
    apply ENNReal.ofReal_le_ofReal
    by_cases h2 : n=2
    · simp only [low,ker,scalar,h2,if_true] at hK ⊢
      simp only [h2,if_true] at hH
      rw [one_div,Real.log_inv] at hK
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith
    · simp only [low,ker,scalar,h2,if_false] at hK ⊢
      simp only [h2,if_false] at hH
      rw [one_div,inv_pow,inv_inv] at hK
      linarith
lemma G_high {n : ℕ} (hn : 2≤n) {r : ℝ} (hr : r<1/2)
    {u y : E n} (hu : u∈S n r) (hy : y∈A n) :
    G n u y≤ENNReal.ofReal (high n) := by
  have hd := A_cross hn hr hu hy
  have he : u≠y := by intro h; rw [h,sub_self,norm_zero] at hd; norm_num at hd
  have hK := scalar_anti n (by norm_num : (0:ℝ)<1/4) hd
  have hH := (H_bounds_A hn (S_inside (hr.trans (by norm_num)) hu) hy).1
  rw [G,if_neg he]
  apply ENNReal.ofReal_le_ofReal
  by_cases h2 : n=2
  · simp only [high,ker,scalar,h2,if_true] at hK ⊢
    simp only [h2,if_true] at hH
    rw [one_div,Real.log_inv] at hK
    rw [show (8:ℝ)=4*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  · simp only [high,ker,scalar,h2,if_false] at hK ⊢
    simp only [h2,if_false] at hH
    rw [one_div,inv_pow,inv_inv] at hK
    linarith

lemma G_symm (n : ℕ) (x y : E n) : G n x y=G n y x := by
  have hq : q n x y=q n y x := by unfold q; rw [real_inner_comm x y,mul_comm (‖x‖^2)]
  have he : ker n (x-y)=ker n (y-x) := by unfold ker; rw [norm_sub_rev]
  by_cases h : x=y
  · simp [h]
  · simp [G,h,Ne.symm h,he,H,hq]

def cross (n : ℕ) (μ ν : Measure (E n)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y,G n x y ∂ν ∂μ
lemma cross_symm {n : ℕ} (μ ν : Measure (E n)) [SFinite μ] [SFinite ν] :
    cross n μ ν=cross n ν μ := by
  unfold cross
  rw [lintegral_lintegral_swap (G_measurable n).aemeasurable]
  simp_rw [G_symm n]
lemma cross_left {n : ℕ} (μ ν l : Measure (E n)) (a b : ℝ≥0∞) :
    cross n (a•μ+b•ν) l=a*cross n μ l+b*cross n ν l := by
  unfold cross
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure]
  rfl
lemma cross_right {n : ℕ} (μ ν l : Measure (E n)) (a b : ℝ≥0∞)
    [SFinite μ] [SFinite ν] [SFinite l] :
    cross n μ (a•ν+b•l)=a*cross n μ ν+b*cross n μ l := by
  rw [cross_symm μ _,cross_left]
  rw [cross_symm ν μ,cross_symm l μ]
lemma energy_mix {n : ℕ} (l s : Measure (E n)) [SFinite l] [SFinite s]
    {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    energy n (ENNReal.ofReal (1-t)•l+ENNReal.ofReal t•s)=
      ENNReal.ofReal (1-t)^2*energy n l +
      ENNReal.ofReal (2*t*(1-t))*cross n s l + ENNReal.ofReal t^2*energy n s := by
  change cross n (_+_) (_+_)=_
  rw [cross_left,cross_right,cross_right,cross_symm l s]
  rw [show ENNReal.ofReal (2*t*(1-t)) = 2*ENNReal.ofReal t*ENNReal.ofReal (1-t) by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num)]
    norm_num]
  change _=ENNReal.ofReal (1-t)^2*cross n l l+_+ENNReal.ofReal t^2*cross n s s
  ring

lemma ae_carried {n : ℕ} {μ : Measure (E n)} {C : Set (E n)} (h : carried μ C) :
    ∀ᵐ x ∂μ,x∈C := by
  rw [ae_iff]; exact h
lemma energy_lower_A {n : ℕ} (hn : 2≤n) {l : Measure (E n)}
    (hp : prob l) (hc : carried l (A n)) : ENNReal.ofReal (low n)≤energy n l := by
  have ha := ae_carried hc
  have hinner : ∀ᵐ x ∂l, ENNReal.ofReal (low n)≤∫⁻ y,G n x y ∂l := by
    filter_upwards [ha] with x hx
    calc
      _ = ∫⁻ _ : E n, ENNReal.ofReal (low n) ∂l := by rw [lintegral_const,(show l univ=1 from hp),mul_one] 
      _ ≤ _ := lintegral_mono_ae (by filter_upwards [ha] with y hy; exact G_low hn hx hy)
  calc
    _ = ∫⁻ _ : E n, ENNReal.ofReal (low n) ∂l := by rw [lintegral_const,(show l univ=1 from hp),mul_one]
    _ ≤ _ := lintegral_mono_ae hinner
lemma cross_upper_A {n : ℕ} (hn : 2≤n) {r : ℝ} (hr : r<1/2)
    {s l : Measure (E n)} (hs : prob s) (hsc : carried s (S n r)) (hl : prob l) (hlc : carried l (A n)) :
    cross n s l≤ENNReal.ofReal (high n) := by
  have hinner : ∀ᵐ u ∂s, (∫⁻ y,G n u y ∂l)≤ENNReal.ofReal (high n) := by
    filter_upwards [ae_carried hsc] with u hu
    calc
      _ ≤ ∫⁻ _ : E n, ENNReal.ofReal (high n) ∂l := lintegral_mono_ae (by
        filter_upwards [ae_carried hlc] with y hy; exact G_high hn hr hu hy)
      _ = _ := by rw [lintegral_const,(show l univ=1 from hl),mul_one]
  unfold cross
  calc
    _ ≤ ∫⁻ _ : E n, ENNReal.ofReal (high n) ∂s := lintegral_mono_ae hinner
    _ = _ := by rw [lintegral_const,(show s univ=1 from hs),mul_one]

lemma carried_mixture {n : ℕ} {C : Set (E n)} {l s : Measure (E n)} (hl : admissible C l)
    (hs : admissible C s) {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    admissible C (ENNReal.ofReal (1-t)•l+ENNReal.ofReal t•s) := by
  refine ⟨?_,carried_add_smul hl.2 hs.2 _ _⟩
  have h1 := hl.1
  have h2 := hs.1
  unfold prob at h1 h2 ⊢
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,h1,h2,mul_one,mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht1.le) ht.le]
  norm_num

lemma carried_A_of_zero {n : ℕ} {r : ℝ} {l : Measure (E n)} (hc : carried l (K n r)) (hz : l (S n r)=0) :
    carried l (A n) := by
  unfold carried at hc ⊢
  have sub : (A n)ᶜ⊆S n r ∪ (K n r)ᶜ := by
    intro x hx
    by_cases he : x∈S n r
    · exact Or.inl he
    · right; exact fun h => h.elim he hx
  exact nonpos_iff_eq_zero.mp ((measure_mono sub).trans
    ((measure_union_le _ _).trans (by rw [hz,hc,zero_add])))

theorem eq_mass_sphere {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) {r : ℝ}
    (hr : 0<r) (hr' : r<1/2) {l : Measure (E n)} (h : equilibrium (K n r) l) :
    0<l (S n r) := by
  by_contra hnpos
  have hz : l (S n r)=0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnpos)
  have hc := carried_A_of_zero h.1.2 hz
  let s := sigma n r
  have hs : admissible (K n r) s := ⟨sigma_prob p hr,carried_mono (sigma_carried n r) subset_union_left⟩
  have hsI : energy n s<∞ := p.energy_fin _ (std_S n hr) ⟨S_compact _ _, S_inside (hr'.trans (by norm_num))⟩
  have hlI : energy n l<∞ := (h.2 s hs).trans_lt hsI
  have hlow := energy_lower_A hn h.1.1 hc
  have hh := cross_upper_A hn hr' hs.1 (sigma_carried n r) h.1.1 hc
  have hj : cross n s l<energy n l := hh.trans_lt (((ENNReal.ofReal_lt_ofReal_iff ((high_nonneg n).trans_lt (low_gt_high hn))).2 (low_gt_high hn)).trans_le hlow)
  have hJ : cross n s l<∞ := hj.trans hlI
  obtain ⟨t,ht,ht1,hmix⟩ := GreenVariation.mix_lt hlI.ne hJ.ne hsI.ne hj
  letI : IsFiniteMeasure l := prob_finite h.1.1
  letI : IsFiniteMeasure s := prob_finite hs.1
  have hm := carried_mixture h.1 hs ht ht1
  have he := h.2 _ hm
  rw [energy_mix l s ht ht1] at he
  exact (not_lt_of_ge he) hmix

theorem eq_exists {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (ep : EquilibriumPrior n)
    {r : ℝ} (hr : 0<r) (hr' : r<1/2) : ∃ l : Measure (E n), equilibrium (K n r) l ∧ energy n l<∞ := by
  apply ep (K n r) (K_inside hn hr')
  exact ⟨sigma n r,⟨sigma_prob p hr,carried_mono (sigma_carried n r) subset_union_left⟩,
    p.energy_fin _ (std_S n hr) ⟨S_compact _ _,S_inside (hr'.trans (by norm_num))⟩⟩
theorem eq_distinct {n : ℕ} (hn : 2≤n) (p : SurfacePrior n)
    {r s : ℝ} (hr : 0<r) (hr' : r<1/2) (hrs : r≠s) {l m : Measure (E n)}
    (hl : equilibrium (K n r) l) (hm : equilibrium (K n s) m) : l≠m := by
  have hp := eq_mass_sphere hn p hr hr' hl
  have hz : m (S n r)=0 := by
    have hd := sep_K hn hr' hrs
    have sub : S n r⊆(K n s)ᶜ := fun x hx=>fun h=>Set.disjoint_left.mp hd hx h
    exact nonpos_iff_eq_zero.mp ((measure_mono sub).trans hm.1.2.le)
  intro he
  rw [he,hz] at hp
  exact lt_irrefl _ hp
lemma energy_dirac_zero (n : ℕ) : energy n (Measure.dirac (0:E n))=∞ := by
  simp [energy,G]

end
end Baratchart
