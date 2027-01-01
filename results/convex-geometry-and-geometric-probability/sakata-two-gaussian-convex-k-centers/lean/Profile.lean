import Fubini
import MassBounds
namespace Sakata
open Set Filter MeasureTheory Real Topology
noncomputable section

abbrev I := Icc (0:ℝ) 1
def h (k:ℕ) : ℝ := ((k:ℝ)+1)⁻¹
def δ (k:ℕ) : ℝ := (h k)^2
def η (k:ℕ) : ℝ := (h k)^3
def A (ρ w t:ℝ) : ℝ := massInterval ρ (w*t)/mass ρ
def B (ρ e t:ℝ) : ℝ := massInterval ρ (e*f t)/(2*e)
def C (ρ w t:ℝ) : ℝ := massInterval ρ (w*t)/(2*w)
def S (k:ℕ) (s:ℝ) : ℝ := (∫ t in I, G (δ k) (s-t)*A (δ k) (h k) t*B (δ k) (η k) t)/mass (δ k)
def Lh (σ:ℝ) (k:ℕ) (s:ℝ) : ℝ := ∫ t in I,G σ (s-t)*C σ (h k) t*B σ (η k) t
def Llim (σ s:ℝ) : ℝ := ∫ t in I, p t * G σ (s-t)
def smallNorm (n k:ℕ) : ℝ := (massInterval (δ k) (η k))^n * mass (δ k)^2 * (2*η k)
def largeNorm (n:ℕ) (σ:ℝ) (k:ℕ) : ℝ := (massInterval σ (η k))^n * (2*h k) * (2*η k)

lemma h_pos (k:ℕ) : 0<h k := by unfold h; positivity
lemma δ_pos (k:ℕ) : 0<δ k := pow_pos (h_pos k) _
lemma η_pos (k:ℕ) : 0<η k := pow_pos (h_pos k) _
lemma h_lim : Tendsto h atTop (𝓝 0) := by
  unfold h
  have H := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))
  simpa only [one_div] using H
lemma δ_lim : Tendsto δ atTop (𝓝 0) := by
  unfold δ
  simpa only [zero_pow (by decide : (2:ℕ)≠0)] using h_lim.pow 2
lemma η_lim : Tendsto η atTop (𝓝 0) := by
  unfold η
  simpa only [zero_pow (by decide : (3:ℕ)≠0)] using h_lim.pow 3
lemma h_inv (k:ℕ) : (h k)⁻¹=(k:ℝ)+1 := by simp [h]
lemma smallNorm_pos (n k:ℕ) : 0<smallNorm n k := by
  unfold smallNorm
  exact mul_pos (mul_pos (pow_pos (mi_pos _ (η_pos k)) _) (pow_pos (mass_pos (δ_pos k)) _)) (by have := η_pos k; positivity)
lemma largeNorm_pos (n k:ℕ) (σ:ℝ) : 0<largeNorm n σ k := by
  unfold largeNorm
  exact mul_pos (mul_pos (pow_pos (mi_pos _ (η_pos k)) _) (by have := h_pos k; positivity)) (by have := η_pos k; positivity)

lemma A_bounds {ρ w t:ℝ} (hρ:0<ρ) : 0≤A ρ w t ∧ A ρ w t≤1 := by
  exact ⟨div_nonneg (mi_nonneg _ _) (mass_pos hρ).le,(div_le_one (mass_pos hρ)).mpr (mi_le_mass hρ _)⟩
lemma B_bounds {ρ e t:ℝ} (he:0<e) (ht:t∈I) :
    0≤B ρ e t ∧ B ρ e t≤f t ∧ f t*G ρ e≤B ρ e t := by
  have hf:=f_bounds ht
  have hfe:0≤e*f t := mul_nonneg he.le (by linarith [hf.1])
  have he2:0<2*e := by positivity
  refine ⟨div_nonneg (mi_nonneg _ _) he2.le,?_,?_⟩
  · apply (div_le_iff₀ he2).2
    exact (mi_upper ρ hfe).trans_eq (by ring)
  · apply (le_div_iff₀ he2).2
    have g : G ρ e≤G ρ (e*f t) := G_anti (by rw [abs_of_nonneg hfe,abs_of_pos he]; exact mul_le_of_le_one_right he.le hf.2)
    calc
      f t*G ρ e*(2*e) = (2*(e*f t))*G ρ e := by ring
      _ ≤ (2*(e*f t))*G ρ (e*f t) := mul_le_mul_of_nonneg_left g (by positivity)
      _ ≤ massInterval ρ (e*f t) := mi_lower ρ hfe
lemma C_bounds {ρ w t:ℝ} (hw:0<w) (ht:t∈I) :
    0≤C ρ w t ∧ C ρ w t≤t ∧ t*G ρ w≤C ρ w t := by
  have hwt:=mul_nonneg hw.le ht.1
  have hw2:0<2*w := by positivity
  refine ⟨div_nonneg (mi_nonneg _ _) hw2.le,?_,?_⟩
  · exact (div_le_iff₀ hw2).2 ((mi_upper ρ hwt).trans_eq (by ring))
  · apply (le_div_iff₀ hw2).2
    have g : G ρ w≤G ρ (w*t) := G_anti (by rw [abs_of_nonneg hwt,abs_of_pos hw]; exact mul_le_of_le_one_right hw.le ht.2)
    calc
      t*G ρ w*(2*w) = (2*(w*t))*G ρ w := by ring
      _ ≤ (2*(w*t))*G ρ (w*t) := mul_le_mul_of_nonneg_left g (by positivity)
      _ ≤ massInterval ρ (w*t) := mi_lower ρ hwt

lemma mi_w_cont (ρ w:ℝ) (hw:0≤w) : ContinuousOn (fun t=>massInterval ρ (w*t)) I :=
  (mi_cont_on ρ).comp (continuous_const.mul continuous_id).continuousOn (fun t ht=>mul_nonneg hw ht.1)
lemma mi_e_cont (ρ e:ℝ) (he:0≤e) : ContinuousOn (fun t=>massInterval ρ (e*f t)) I :=
  (mi_cont_on ρ).comp (by unfold f; fun_prop) (fun t ht=>mul_nonneg he (by linarith [(f_bounds ht).1]))
lemma A_cont (ρ w:ℝ) (hw:0≤w) : ContinuousOn (A ρ w) I := (mi_w_cont ρ w hw).div_const _
lemma B_cont (ρ e:ℝ) (he:0≤e) : ContinuousOn (B ρ e) I := (mi_e_cont ρ e he).div_const _
lemma C_cont (ρ w:ℝ) (hw:0≤w) : ContinuousOn (C ρ w) I := (mi_w_cont ρ w hw).div_const _
lemma S_int (k:ℕ) (s:ℝ) : IntegrableOn (fun t=>G (δ k) (s-t)*A (δ k) (h k) t*B (δ k) (η k) t) I :=
  (((G_cont (δ k)).comp (continuous_const.sub continuous_id)).continuousOn.mul (A_cont _ _ (h_pos k).le) |>.mul (B_cont _ _ (η_pos k).le)).integrableOn_compact isCompact_Icc
lemma Lh_int (σ:ℝ) (k:ℕ) (s:ℝ) : IntegrableOn (fun t=>G σ (s-t)*C σ (h k) t*B σ (η k) t) I :=
  (((G_cont σ).comp (continuous_const.sub continuous_id)).continuousOn.mul (C_cont _ _ (h_pos k).le) |>.mul (B_cont _ _ (η_pos k).le)).integrableOn_compact isCompact_Icc
lemma Llim_int (σ s:ℝ) : IntegrableOn (fun t=>p t*G σ (s-t)) I := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  unfold p f G; fun_prop

lemma S_actual (n k:ℕ) (s:ℝ) : potential (wedge n (h k) (η k)) (δ k) (axis n s)/smallNorm n k = S k s := by
  rw [axial_formula n (h_pos k) (η_pos k)]
  unfold smallNorm S A B
  rw [← integral_const_mul,← integral_div,← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by
    have hp := mass_pos (δ_pos k)
    have he := η_pos k
    have hm := mi_pos (δ k) he
    field_simp [hp.ne',he.ne',hm.ne'] <;> ring
lemma Lh_actual (n k:ℕ) (σ s:ℝ) : potential (wedge n (h k) (η k)) σ (axis n s)/largeNorm n σ k = Lh σ k s := by
  rw [axial_formula n (h_pos k) (η_pos k)]
  unfold largeNorm Lh C B
  rw [← integral_const_mul,← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by
    have hw := h_pos k
    have he := η_pos k
    have hm := mi_pos σ he
    field_simp [hw.ne',he.ne',hm.ne'] <;> ring

lemma Llim_le_one {σ s:ℝ} : Llim σ s≤1 := by
  calc
    Llim σ s ≤ ∫ t in I,(1:ℝ) := setIntegral_mono_on (Llim_int σ s) (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc (fun t ht=>by
      exact (mul_le_mul (p_bounds ht).2 (G_le σ _) (G_pos σ _).le zero_le_one).trans_eq (one_mul _))
    _=1 := by rw [setIntegral_const,Measure.real,Real.volume_Icc] <;> norm_num
lemma Llim_nonneg (σ s:ℝ) : 0≤Llim σ s := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  exact mul_nonneg (p_bounds ht).1 (G_pos _ _).le

lemma Lh_squeeze (σ:ℝ) (k:ℕ) (s:ℝ) :
    G σ (h k)*G σ (η k)*Llim σ s≤Lh σ k s ∧ Lh σ k s≤Llim σ s := by
  constructor
  · unfold Lh Llim
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((Llim_int σ s).const_mul _) (Lh_int σ k s) measurableSet_Icc
    intro t ht
    have hC:=C_bounds (ρ:=σ) (h_pos k) ht
    have hB:=B_bounds (ρ:=σ) (η_pos k) ht
    have hf:=f_bounds ht
    have H:=mul_le_mul hC.2.2 hB.2.2 (mul_nonneg (by linarith [hf.1]) (G_pos σ _).le) hC.1
    have H' := mul_le_mul_of_nonneg_left H (G_pos σ (s-t)).le
    unfold p
    convert H' using 1 <;> ring
  · unfold Lh Llim
    apply setIntegral_mono_on (Lh_int σ k s) (Llim_int σ s) measurableSet_Icc
    intro t ht
    have hC:=C_bounds (ρ:=σ) (h_pos k) ht
    have hB:=B_bounds (ρ:=σ) (η_pos k) ht
    have H:=mul_le_mul hC.2.1 hB.2.1 hB.1 ht.1
    have H' := mul_le_mul_of_nonneg_left H (G_pos σ (s-t)).le
    unfold p
    convert H' using 1 <;> ring
end
end Sakata
