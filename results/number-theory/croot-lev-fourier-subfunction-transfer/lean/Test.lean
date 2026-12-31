import Sampling
open Finset Complex
namespace CrootLev
noncomputable section

variable {p : ℕ} [NeZero p] [Fact p.Prime]

theorem avg_dilate (f : ZMod p→ℝ) {a : ZMod p} (ha : a≠0) :
  avg (fun x=>f (a*x))=avg f := by
  unfold avg; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun x=>rfl)

theorem hat_dilate (f : ZMod p→ℝ) {a : ZMod p} (ha : a≠0) (z : ZMod p) :
  hat (fun x=>f (a*x)) z=hat f (z/a) := by
  unfold hat avgC; congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft₀ a ha)
  intro x
  change (f (a*x):ℂ)*char (z*x)=(f (a*x):ℂ)*char ((z/a)*(a*x))
  rw [←mul_assoc,div_mul_cancel₀ _ ha]

theorem l1_dilate (f : ZMod p→ℝ) {a : ZMod p} (ha : a≠0) :
  fourierL1 (fun x=>f (a*x))=fourierL1 f := by
  unfold fourierL1
  simp_rw [hat_dilate f ha,div_eq_mul_inv]
  exact Fintype.sum_equiv (Equiv.mulRight₀ a⁻¹ (inv_ne_zero ha)) _ _ (fun x=>rfl)

theorem l1_shift (f : ZMod p→ℝ) (a : ZMod p) :
  fourierL1 (fun x=>f (x-a))=fourierL1 f := by
  unfold fourierL1
  simp_rw [shift_hat,norm_mul,char_norm,one_mul]

theorem scaled_mean (hp : 3≤p) (n i Q : ℕ) :
  avg (fun x=>smooth p Q (powerScale n i*x-1))=0 := by
  rw [avg_dilate (fun x=>smooth p Q (x-1)) (powerScale_ne hp n i),avg_translate_sub,smooth_mean]

theorem smoothed_mean (hp : 3≤p) (n Q : ℕ) : avg (smoothedTest p n Q)=0 := by
  change avg (fun x=>(n:ℝ)⁻¹*∑ i∈range n,smooth p Q (powerScale n i*x-1))=0
  rw [avg_mul,avg_sum]
  simp [scaled_mean hp]

theorem scaled_l1 (hp : 3≤p) (n i Q : ℕ) :
  fourierL1 (fun x=>smooth p Q (powerScale n i*x-1))=fourierL1 (smooth p Q) := by
  rw [l1_dilate (fun x=>smooth p Q (x-1)) (powerScale_ne hp n i),l1_shift]

theorem smoothed_spectral_l1 (hp : 3≤p) {n K Q : ℕ} (hn : 0<n) (hK : 0<K) (hQ : 0<Q)
    (hPQ : p≤2*K*Q) : fourierL1 (smoothedTest p n Q)≤4+2*Real.log K := by
  unfold fourierL1
  have H (z : ZMod p) : ‖hat (smoothedTest p n Q) z‖≤(n:ℝ)⁻¹*∑ i∈range n,‖hat (fun x=>smooth p Q (powerScale n i*x-1)) z‖ := by
    change ‖hat (fun x=>(n:ℝ)⁻¹*∑ i∈range n,smooth p Q (powerScale n i*x-1)) z‖≤_
    rw [hat_scale,hat_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply (sum_le_sum (fun z hz=>H z)).trans
  rw [←mul_sum,sum_comm]
  have Hsum : (∑ i∈range n,∑ z:ZMod p,‖hat (fun x=>smooth p Q (powerScale n i*x-1)) z‖) =
      ∑ i∈range n, fourierL1 (smooth p Q) := by
    apply sum_congr rfl
    intro i hi
    exact scaled_l1 hp n i Q
  rw [Hsum,sum_const,card_range,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hn.ne'),one_mul]
  exact smooth_l1_spectral hK hQ hPQ

theorem scaled_error (hp : 3≤p) (n i : ℕ) {Q : ℕ} (hQ : 0<Q) :
  avg (fun x=>|smooth p Q (powerScale n i*x-1)-idealBase p (powerScale n i*x)|)≤6*(Q:ℝ)/p := by
  change avg (fun x=>|smooth p Q (powerScale n i*x-1)-baseSign p (powerScale n i*x-1)|)≤_
  rw [avg_dilate (fun x=>|smooth p Q (x-1)-baseSign p (x-1)|) (powerScale_ne hp n i),avg_translate_sub (fun x=>|smooth p Q x-baseSign p x|) 1]
  exact smooth_l1_error hp hQ

theorem smoothed_raw_error (hp : 3≤p) {n Q : ℕ} (hn : 0<n) (hQ : 0<Q) :
  avg (fun x=>|smoothedTest p n Q x-rawTest p n x|)≤6*(Q:ℝ)/p := by
  have H : ∀ x:ZMod p,|smoothedTest p n Q x-rawTest p n x|≤
      (n:ℝ)⁻¹*∑ i∈range n,|smooth p Q (powerScale n i*x-1)-idealBase p (powerScale n i*x)| := by
    intro x
    unfold smoothedTest rawTest
    rw [←mul_sub,←sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have H' := avg_mono H
  rw [avg_mul,avg_sum] at H'
  apply H'.trans
  have E : ∑ i∈range n, avg (fun x=>|smooth p Q (powerScale n i*x-1)-idealBase p (powerScale n i*x)|)≤
      ∑ _i∈range n,6*(Q:ℝ)/p:=sum_le_sum (fun i hi=>scaled_error hp n i hQ)
  have E' := mul_le_mul_of_nonneg_left E (inv_nonneg.mpr (Nat.cast_nonneg n : 0≤(n:ℝ)))
  simp only [sum_const,card_range,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hn.ne' : (n:ℝ)≠0),one_mul] at E'
  exact E'

/-- Actual smoothed test vs block raw average, with all grid and smoothing errors. -/
theorem smoothed_block_error {n L r Q : ℕ} (hp : 3≤p) (hn : 0<n) (hL : 0<L) (hQ : 0<Q)
    (hpEq : p=2^n*L+r) (hr : r<2^n) (hrL : r<L) :
  avg (fun x=>|smoothedTest p n Q x-blockRaw n L x|)≤6*(Q:ℝ)/p+4*(2:ℝ)^(2*n)/p := by
  have H: ∀ x:ZMod p,|smoothedTest p n Q x-blockRaw n L x|≤
    |smoothedTest p n Q x-rawTest p n x|+|rawTest p n x-blockRaw n L x| :=
    fun x=>abs_sub_le _ _ _
  apply (avg_mono H).trans
  rw [avg_add]
  exact add_le_add (smoothed_raw_error hp hn hQ) (grid_error hn hL hp hpEq hr hrL)

end
end CrootLev
