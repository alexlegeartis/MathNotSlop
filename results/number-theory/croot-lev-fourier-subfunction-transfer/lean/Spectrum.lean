import Smooth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Finset Complex
namespace CrootLev
noncomputable section

variable {p : ℕ} [NeZero p]

def centerFreq (z : ZMod p) : ℕ := min z.val (p-z.val)

theorem centerFreq_pos {z : ZMod p} (hz : z≠0) : 0<centerFreq z := by
  exact lt_min (ZMod.val_pos.mpr hz) (Nat.sub_pos_of_lt z.val_lt)

theorem char_exp (z : ZMod p) : char z=Complex.exp (I*((2*Real.pi*(z.val:ℝ)/(p:ℝ):ℝ):ℂ)) := by
  rw [char,root,←Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem chord_lower (z : ZMod p) : 4*(centerFreq z:ℝ)/(p:ℝ)≤‖1-char z‖ := by
  have hp : 0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have hz : (z.val:ℝ)<p:=by exact_mod_cast z.val_lt
  let k:=centerFreq z
  have hk : (k:ℝ)≤p/2:=by
    have H : 2*k≤p:=by unfold k centerFreq; omega
    have H' : (2:ℝ)*(k:ℝ)≤p := by exact_mod_cast H
    linarith
  have harg : 0≤Real.pi*(k:ℝ)/p:=by positivity
  have harg2 : Real.pi*(k:ℝ)/p≤Real.pi/2:=by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]
  have hs := Real.mul_le_sin harg harg2
  have hs0 : 0≤Real.sin (Real.pi*(k:ℝ)/p):=by
    exact (mul_nonneg (by positivity) harg).trans hs
  have Hsin : Real.sin (Real.pi*(z.val:ℝ)/p)=Real.sin (Real.pi*(k:ℝ)/p) := by
    by_cases h : z.val≤p-z.val
    · simp [k,centerFreq,min_eq_left h]
    · have h' : p-z.val≤z.val:=by omega
      simp only [k,centerFreq,min_eq_right h',Nat.cast_sub z.val_lt.le]
      rw [show Real.pi*((p:ℝ)-(z.val:ℝ))/p=Real.pi-Real.pi*(z.val:ℝ)/p by field_simp [hp.ne'],Real.sin_pi_sub]
  rw [←norm_neg,neg_sub,char_exp,norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*Real.pi*(z.val:ℝ)/p)/2=Real.pi*(z.val:ℝ)/p by ring,Hsin,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have E : (2/Real.pi)*(Real.pi*(k:ℝ)/p)=2*(k:ℝ)/p:=by field_simp [Real.pi_ne_zero,hp.ne']
  rw [E] at hs
  dsimp [k] at hs ⊢
  calc 4*(centerFreq z:ℝ)/(p:ℝ)=2*(2*(centerFreq z:ℝ)/p):=by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

theorem geom_norm_card (w : ℂ) (hw : ‖w‖=1) (Q : ℕ) : ‖∑ j∈range Q,w^j‖≤Q:=by
  apply (norm_sum_le _ _).trans
  simp [norm_pow,hw]

theorem geom_norm_chord (w : ℂ) (hw : ‖w‖=1) (hw1 : w≠1) (Q : ℕ) :
  ‖∑ j∈range Q,w^j‖≤2/‖1-w‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hw1.symm))).mpr
  rw [←norm_mul,geom_sum_mul_neg]
  exact (norm_sub_le _ _).trans (by norm_num [norm_pow,hw])

theorem char_mul_nat (z : ZMod p) (j : ℕ) : char (z*(j:ZMod p))=(char z)^j := by
  rw [←ZMod.natCast_zmod_val z,←Nat.cast_mul,char_natCast,char_natCast,pow_mul]

theorem sign_hat_bound (z : ZMod p) (hz : z≠0) : ‖hat (baseSign p) z‖≤1/(centerFreq z:ℝ) := by
  have hp : 0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have hk : 0<(centerFreq z:ℝ):=by exact_mod_cast centerFreq_pos hz
  have hq : 2^1*(p/2)≤p:=by norm_num; omega
  change ‖hat (blockParity 1 (p/2)) z‖≤_
  rw [block_hat hq z,dyadicPoly_succ]
  simp only [dyadicPoly,zero_add,pow_zero,range_one,sum_singleton,parity,negCount,Nat.cast_ofNat,one_pow,mul_one]
  simp only [Complex.ofReal_one,one_mul]
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  have H₁ : ‖1-(char z)^(p/2)‖≤2:=(norm_sub_le _ _).trans (by norm_num [norm_pow,char_norm])
  have H₂ := geom_norm_chord (char z) (char_norm z) (fun h=>hz ((char_eq_one_iff z).mp h)) (p/2)
  have H₃ : 0<‖1-char z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>hz ((char_eq_one_iff z).mp h.symm)))
  have H₄ := chord_lower z
  have H₅ : 2/‖1-char z‖≤(p:ℝ)/(2*(centerFreq z:ℝ)) := by
    apply (div_le_div_iff₀ H₃ (by positivity)).mpr
    have H:=mul_le_mul_of_nonneg_left H₄ hp.le
    rw [mul_div_cancel₀ _ hp.ne'] at H
    linarith
  calc
    _ = (p:ℝ)⁻¹*(‖1-(char z)^(p/2)‖*‖∑ r∈range (p/2),char z^r‖):=by ring
    _ ≤ (p:ℝ)⁻¹*(2*((p:ℝ)/(2*(centerFreq z:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      exact mul_le_mul H₁ (H₂.trans H₅) (norm_nonneg _) (by norm_num)
    _ = _ := by field_simp [hp.ne',hk.ne']

theorem smooth_hat_bound {K Q : ℕ} (hQ : 0<Q) (hK : 0<K) (hP : p≤2*K*Q)
    (z : ZMod p) (hz : z≠0) :
    ‖hat (smooth p Q) z‖≤1/(centerFreq z:ℝ) ∧
      ‖hat (smooth p Q) z‖≤(K:ℝ)/(centerFreq z:ℝ)^2 := by
  have hp : 0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have hk : 0<(centerFreq z:ℝ):=by exact_mod_cast centerFreq_pos hz
  have hQ' : 0<(Q:ℝ):=by exact_mod_cast hQ
  have Hs:=sign_hat_bound z hz
  rw [smooth_hat,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  simp_rw [char_mul_nat]
  have H₁ := geom_norm_card (char z) (char_norm z) Q
  have H₂ := geom_norm_chord (char z) (char_norm z) (fun h=>hz ((char_eq_one_iff z).mp h)) Q
  have H₃ : 0<‖1-char z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>hz ((char_eq_one_iff z).mp h.symm)))
  have H₄ := chord_lower z
  have H₅ : 2/‖1-char z‖≤(p:ℝ)/(2*(centerFreq z:ℝ)) := by
    apply (div_le_div_iff₀ H₃ (by positivity)).mpr
    have H:=mul_le_mul_of_nonneg_left H₄ hp.le
    rw [mul_div_cancel₀ _ hp.ne'] at H
    linarith
  constructor
  · calc _ ≤ ((Q:ℝ)⁻¹*Q)*(1/(centerFreq z:ℝ)):=by
          apply mul_le_mul _ Hs (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left H₁ (inv_nonneg.mpr hQ'.le)
         _ = _ := by rw [inv_mul_cancel₀ hQ'.ne',one_mul]
  · have H6 : (Q:ℝ)⁻¹*((p:ℝ)/(2*(centerFreq z:ℝ)))≤K/(centerFreq z:ℝ):=by
      have Hpr : (p:ℝ)≤2*(K:ℝ)*Q:=by exact_mod_cast hP
      rw [←div_eq_inv_mul]
      apply (div_le_iff₀ hQ').mpr
      apply (div_le_iff₀ (by positivity : 0<2*(centerFreq z:ℝ))).mpr
      field_simp [hk.ne']
      nlinarith
    calc _ ≤ ((Q:ℝ)⁻¹*((p:ℝ)/(2*(centerFreq z:ℝ))))*(1/(centerFreq z:ℝ)):=by
          apply mul_le_mul _ Hs (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (H₂.trans H₅) (inv_nonneg.mpr hQ'.le)
         _ ≤ ((K:ℝ)/(centerFreq z:ℝ))*(1/(centerFreq z:ℝ)):=mul_le_mul_of_nonneg_right H6 (by positivity)
         _ = _ := by ring

def envelope (K k : ℕ) : ℝ := if k=0 then 0 else if k≤K then 1/(k:ℝ) else (K:ℝ)/(k:ℝ)^2

theorem envelope_nonneg (K k : ℕ) : 0≤envelope K k := by unfold envelope; split_ifs <;> positivity

theorem harmonic_bound (N : ℕ) : ∑ j∈range N,(1:ℝ)/(j+1)≤1+Real.log N := by
  induction N with
  | zero=>simp
  | succ N ih=>
    by_cases hN : N=0
    · subst N; norm_num
    · have hN' : 0<(N:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hN
      have H := Real.log_le_sub_one_of_pos (div_pos hN' (by positivity : 0<(N:ℝ)+1))
      rw [Real.log_div hN'.ne' (by positivity : (N:ℝ)+1≠0)] at H
      have He : (N:ℝ)/((N:ℝ)+1)-1= -(1/((N:ℝ)+1)) :=by field_simp; ring
      rw [He] at H
      rw [sum_range_succ]
      push_cast
      linarith

theorem envelope_sum_large {K : ℕ} (hK : 0<K) (N : ℕ) (hN : K≤N) :
    ∑ j∈range N,envelope K (j+1)≤1+Real.log K+(K:ℝ)*(1/(K:ℝ)-1/(N:ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base=>
    have H : ∑ j∈range K,envelope K (j+1)=∑ j∈range K,(1:ℝ)/(j+1):=by
      apply sum_congr rfl; intro j hj
      simp [envelope,Nat.succ_le_iff.mpr (mem_range.mp hj)]
    rw [H]
    simpa using harmonic_bound K
  | succ N hN ih=>
    have hN' : 0<(N:ℝ):=by exact_mod_cast hK.trans_le hN
    have hNext : 0<(N:ℝ)+1:=by positivity
    have H : (K:ℝ)/((N:ℝ)+1)^2≤(K:ℝ)*(1/(N:ℝ)-1/((N:ℝ)+1)):=by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      field_simp [hN'.ne',hNext.ne']
      nlinarith [sq_nonneg (N:ℝ)]
    rw [sum_range_succ,envelope,if_neg (by omega : N+1≠0),if_neg (by omega : ¬N+1≤K)]
    push_cast
    linarith

theorem envelope_sum_bound {K : ℕ} (hK : 0<K) (N : ℕ) :
    ∑ j∈range N,envelope K (j+1)≤2+Real.log K := by
  by_cases hN : K≤N
  · have H:=envelope_sum_large hK N hN
    have hK' : (K:ℝ)≠0:=by exact_mod_cast hK.ne'
    have H' : (K:ℝ)*(1/(K:ℝ)-1/(N:ℝ))≤1 := by
      rw [mul_sub,show (K:ℝ)*(1/(K:ℝ))=1 by field_simp [hK']]
      have H0 : 0≤(K:ℝ)*(1/(N:ℝ)):=by positivity
      linarith
    linarith
  · have Hs : ∑ j∈range N,envelope K (j+1)≤∑ j∈range K,envelope K (j+1):=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j hj hnot=>envelope_nonneg _ _)
    have H:=envelope_sum_large hK K le_rfl
    simp at H
    linarith

theorem envelope_zmod_sum {K : ℕ} (hK : 0<K) :
  ∑ z:ZMod p,envelope K z.val≤2+Real.log K := by
  rw [sum_zmod_cast]
  have H : (∑ j∈range p,envelope K (j:ZMod p).val)=∑ j∈range p,envelope K j:=by
    apply sum_congr rfl; intro j hj; rw [ZMod.val_natCast_of_lt (mem_range.mp hj)]
  rw [H]
  obtain ⟨N,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  rw [sum_range_succ']
  simpa [envelope] using envelope_sum_bound hK N

theorem smooth_l1_spectral {K Q : ℕ} (hK : 0<K) (hQ : 0<Q) (hP : p≤2*K*Q) :
  fourierL1 (smooth p Q)≤4+2*Real.log K := by
  have H : ∀ z:ZMod p, ‖hat (smooth p Q) z‖≤envelope K z.val+envelope K (-z).val:=by
    intro z
    by_cases hz : z=0
    · simp [hz,hat_zero,smooth_mean,envelope]
    have h0 := centerFreq_pos hz
    have Hs:=smooth_hat_bound hQ hK hP z hz
    have Henv : ‖hat (smooth p Q) z‖≤envelope K (centerFreq z):=by
      unfold envelope
      rw [if_neg h0.ne']
      split_ifs
      · exact Hs.1
      · exact Hs.2
    by_cases h : z.val≤p-z.val
    · simp only [centerFreq,min_eq_left h] at Henv
      exact Henv.trans (by linarith [envelope_nonneg K (-z).val])
    · haveI : NeZero z := ⟨hz⟩
      simp only [centerFreq,min_eq_right (by omega : p-z.val≤z.val)] at Henv
      rw [←ZMod.val_neg_of_ne_zero z] at Henv
      exact Henv.trans (by linarith [envelope_nonneg K z.val])
  unfold fourierL1
  apply (sum_le_sum (fun z hz=>H z)).trans
  rw [sum_add_distrib]
  have He : (∑ z:ZMod p,envelope K (-z).val)=∑ z:ZMod p,envelope K z.val:=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun x=>rfl)
  rw [He]
  linarith [envelope_zmod_sum (p:=p) hK]

end
end CrootLev
