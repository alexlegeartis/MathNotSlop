import Regular
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def recRows (P : ℕ→DLaw ℕ) (K : ℝ) (hK : 0<K) (n : ℕ) : DLaw (Fin n→ℕ) :=
  iid (recLaw (ae K n) (ae_lt_one hK n).le (highRows P K hK n)) n

theorem sqrt_nat_atTop : Tendsto (fun n : ℕ=>Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem sqrt_ar_zero {K : ℝ} (hK : 0<K) :
    Tendsto (fun n : ℕ=>Real.sqrt n*ar K n) atTop (𝓝 0) := by
  have H := (nar_lim hK).mul (tendsto_inv_atTop_zero.comp sqrt_nat_atTop)
  have E : ∀ᶠ n : ℕ in atTop, (n:ℝ)*ar K n*(Real.sqrt n)⁻¹=Real.sqrt n*ar K n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have Hn : (0:ℝ)<n := by exact_mod_cast hn
    have Hs := Real.sq_sqrt Hn.le
    have Hs0 := (Real.sqrt_pos.mpr Hn).ne'
    field_simp
    rw [Hs]
    ring
  simpa using H.congr' E

theorem scaled_high_mean_zero {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) :
    Tendsto (fun n : ℕ=>Real.sqrt n*ar K n*meanR (highRows P K hK n)) atTop (𝓝 0) := by
  let f := fun n : ℕ=>Real.sqrt n*ar K n*meanR (highRows P K hK n)
  have Hlim := (nar_lim hK).mul (high_scaled_sq R hK)
  have H (n : ℕ) : (f n)^2≤((n:ℝ)*ar K n)*(ar K n*(squareTail (highRows P K hK n) 0).toReal) := by
    have E := mean_square_bound (highRows P K hK n) (high_square_ne_top (splitRows P K hK n) (R.square_finite n))
    have L := mul_le_mul_of_nonneg_left E (show 0≤(n:ℝ)*(ar K n)^2 by positivity)
    dsimp [f]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    rw [show (n:ℝ)*ar K n*(ar K n*(squareTail (highRows P K hK n) 0).toReal)=(n:ℝ)*(ar K n)^2*(squareTail (highRows P K hK n) 0).toReal by ring]
    exact L
  apply tendsto_order.mpr
  constructor
  · intro l hl; exact Eventually.of_forall (fun n=>hl.trans_le (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ar_pos hK n).le) ENNReal.toReal_nonneg))
  · intro ε he
    filter_upwards [Hlim.eventually (gt_mem_nhds (show (K:ℝ)*0<ε^2 by simp [sq_pos_of_pos he]))] with n hn
    show f n<ε
    exact lt_of_not_ge (fun hh => (not_lt_of_ge (pow_le_pow_left₀ he.le hh 2)) ((H n).trans_lt hn))

theorem low_mean_bounded {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) : ∃ B : ℝ,0<B∧∀ᶠ n in atTop,meanR (lowRows P K hK n)≤B := by
  obtain ⟨B,hB,h⟩ := sq_bound_of_ui _ (low_regular R hK).ui
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with n hn
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((mean_le_square _).trans hn)
  simpa [meanR,ENNReal.toReal_ofReal hB.le] using H

theorem scaled_low_mean_zero {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) :
    Tendsto (fun n : ℕ=>Real.sqrt n*ar K n*meanR (lowRows P K hK n)) atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := low_mean_bounded R hK
  have Hlim := (sqrt_ar_zero hK).mul_const B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using Hlim)
  · exact Eventually.of_forall (fun n=>mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ar_pos hK n).le) ENNReal.toReal_nonneg)
  · filter_upwards [h] with n hn
    exact mul_le_mul_of_nonneg_left hn (mul_nonneg (Real.sqrt_nonneg _) (ar_pos hK n).le)

theorem mean_shift_zero {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) :
    Tendsto (fun n : ℕ=>Real.sqrt n*(meanR (P n)-meanR (lowRows P K hK n))) atTop (𝓝 0) := by
  have E (n : ℕ) : meanR (P n)=(1-ar K n)*meanR (lowRows P K hK n)+ar K n*meanR (highRows P K hK n) := by
    have H := mixture_mean_real (splitRows P K hK n) (R.square_finite n)
    rw [ae_real hK] at H
    exact H
  have H (n : ℕ) : Real.sqrt n*(meanR (P n)-meanR (lowRows P K hK n))=
    Real.sqrt n*ar K n*meanR (highRows P K hK n)-Real.sqrt n*ar K n*meanR (lowRows P K hK n) := by rw [E]; ring
  simpa [H] using (scaled_high_mean_zero R hK).sub (scaled_low_mean_zero R hK)

def badW {P : ℕ→DLaw ℕ} {K : ℝ} (hK : 0<K) (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  (recRows P K hK n).prob {z | δ*Real.sqrt n<(revealedSum z:ℝ)}

theorem badW_zero {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n => badW (P:=P) hK n δ) atTop (𝓝 0) := by
  let f := fun n : ℕ=>Real.sqrt n*ar K n*meanR (highRows P K hK n)
  have Hlim := (scaled_high_mean_zero R hK).div_const δ
  have Hlim' : Tendsto (fun n=>ENNReal.ofReal (f n/δ)) atTop (𝓝 0) := by
    simpa [f,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp (by simpa using Hlim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hlim'
  · exact Eventually.of_forall (fun _=>bot_le)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have hs := Real.sqrt_pos.mpr hnR
    let Pn := recRows P K hK n
    let B := ENNReal.ofReal (δ*Real.sqrt n)
    have B0 : B≠0 := (ENNReal.ofReal_pos.mpr (mul_pos hδ hs)).ne'
    have inc : {z : Fin n→ℕ | δ*Real.sqrt n<(revealedSum z:ℝ)}⊆{z | B≤(revealedSum z:ℝ≥0∞)} := by
      intro z hz
      have E := ENNReal.ofReal_le_ofReal (show δ*Real.sqrt n≤(revealedSum z:ℝ) from hz.le)
      simpa [B] using E
    have H := (prob_le Pn inc).trans (markov_prob Pn (fun z=>(revealedSum z:ℝ≥0∞)) B0 ENNReal.ofReal_ne_top)
    have E := record_sum_mean (ae K n) (ae_lt_one hK n).le (highRows P K hK n) n
    change expect Pn (fun z=>(revealedSum z:ℝ≥0∞))=_ at E
    rw [E] at H
    have Hfin : (n:ℝ≥0∞)*ae K n*meanE (highRows P K hK n)/B≠⊤ := by
      rw [div_eq_mul_inv]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_lt (ae_lt_one hK n))) (mean_ne_top _ (high_square_ne_top (splitRows P K hK n) (R.square_finite n)))) (ENNReal.inv_ne_top.mpr B0)
    have Hr := ENNReal.toReal_mono Hfin H
    rw [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ae_real hK] at Hr
    change (badW (P:=P) hK n δ).toReal≤(n:ℝ)*ar K n*meanR (highRows P K hK n)/B.toReal at Hr
    have Bval : B.toReal=δ*Real.sqrt n := ENNReal.toReal_ofReal (mul_nonneg hδ.le hs.le)
    rw [Bval] at Hr
    have Eq : (n:ℝ)*ar K n*meanR (highRows P K hK n)/(δ*Real.sqrt n)=f n/δ := by
      dsimp [f]
      field_simp
      rw [Real.sq_sqrt hnR.le]
      ring
    rw [Eq] at Hr
    unfold badW
    change Pn.prob {z | δ*Real.sqrt n<(revealedSum z:ℝ)}≤_
    rw [← ENNReal.ofReal_toReal (prob_ne_top Pn _)]
    exact ENNReal.ofReal_le_ofReal Hr

theorem badL_bound (P : ℕ→DLaw ℕ) {K : ℝ} (hK : 0<K) (n B : ℕ) :
    (recRows P K hK n).prob {z|B<revealedCount z}≤ENNReal.ofReal (K/(B+1)) := by
  let Pn := recRows P K hK n
  have E : {z : Fin n→ℕ | B<revealedCount z}={z | ((B+1:ℕ):ℝ≥0∞)≤(revealedCount z:ℝ≥0∞)} := by
    ext z
    change B<revealedCount z ↔ ((B+1:ℕ):ℝ≥0∞)≤(revealedCount z:ℝ≥0∞)
    exact_mod_cast (show B<revealedCount z ↔ B+1≤revealedCount z by omega)
  rw [E]
  have H := markov_prob Pn (fun z=>(revealedCount z:ℝ≥0∞)) (by simp : ((B+1:ℕ):ℝ≥0∞)≠0) (by simp : ((B+1:ℕ):ℝ≥0∞)≠⊤)
  have H' := record_count_mean (ae K n) (ae_lt_one hK n).le (highRows P K hK n) n
  change expect Pn _ = _ at H'
  rw [H'] at H
  have Hfin : (n:ℝ≥0∞)*ae K n/((B+1:ℕ):ℝ≥0∞)≠⊤ := by rw [div_eq_mul_inv]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_lt (ae_lt_one hK n))) (ENNReal.inv_ne_top.mpr (by simp))
  have Hr := ENNReal.toReal_mono Hfin H
  rw [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast,ae_real hK,Nat.cast_add,Nat.cast_one] at Hr
  have Hrb := Hr.trans (div_le_div_of_nonneg_right (nar_bound hK n) (by positivity))
  change Pn.prob {z | ((B+1:ℕ):ℝ≥0∞)≤(revealedCount z:ℝ≥0∞)}≤_
  rw [← ENNReal.ofReal_toReal (prob_ne_top Pn _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Nat.cast_add,Nat.cast_one] using Hrb

end
end Janson

