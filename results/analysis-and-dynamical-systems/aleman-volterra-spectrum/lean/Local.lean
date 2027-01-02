import Height
import PowerBound

noncomputable section
open Set MeasureTheory Filter
namespace AV

theorem abs_le_max_end {a b θ t : ℝ} (ht : t∈Icc a b) :
    |t-θ|≤max |a-θ| |b-θ| := by
  apply abs_le.mpr
  have ha := neg_le_abs (a-θ)
  have hb := le_abs_self (b-θ)
  exact ⟨by linarith [ht.1,le_max_left |a-θ| |b-θ|],
    by linarith [ht.2,le_max_right |a-θ| |b-θ|]⟩

theorem max_end_le {a b θ t : ℝ} (ht : t∈Icc a b) :
    max |a-θ| |b-θ| ≤ |t-θ|+(b-a) := by
  have ha : |a-t|≤b-a := by rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]; linarith [ht.2]
  have hb : |b-t|≤b-a := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1]
  exact max_le ((abs_sub_le a t θ).trans (by linarith)) ((abs_sub_le b t θ).trans (by linarith))

theorem exp_log_ratio_bound {d e x R β : ℝ} (hd : 0<d) (he : 0<e) (hR : 0≤R)
    (hx : |x|≤R) (hβ : 0≤β) :
    0≤Real.log (base d e x)-Real.log (base d e R) ∧
    Real.exp (β*(Real.log (base d e x)-Real.log (base d e R)))≤
      ((e+R)/(e+|x|))^β := by
  have h := log_ratio_bound hd he (x:=x) (y:=R) (by rwa [abs_of_nonneg hR])
  rw [abs_of_nonneg hR] at h
  refine ⟨h.1,?_⟩
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 hβ)).trans_eq ?_
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1; ring

def localC (β : ℝ) : ℝ := max (2^β) (6/(1-β))

theorem local_exp {a b d e θ β : ℝ} (hab : a<b) (hd : 0<d) (he : 0<e)
    (hβ : 0<β) (h1 : β<1) :
    ∃ l : ℝ, 0≤l ∧ (∀ t∈Icc a b, l≤Real.log (base d e (t-θ))) ∧
      IntegrableOn (fun t => Real.exp (β*(Real.log (base d e (t-θ))-l))) (Icc a b) volume ∧
      (∫ t in Icc a b, Real.exp (β*(Real.log (base d e (t-θ))-l))) ≤ localC β*(b-a) := by
  let L := b-a
  let R := max |a-θ| |b-θ|
  let l := Real.log (base d e R)
  have hL : 0<L := sub_pos.mpr hab
  have hR : 0≤R := (abs_nonneg _).trans (le_max_left _ _)
  let f := fun t => Real.exp (β*(Real.log (base d e (t-θ))-l))
  have hcont : Continuous f := by
    have hc : Continuous (fun t : ℝ => base d e (t-θ)) := by
      unfold base
      apply continuous_const.max
      apply continuous_const.div (by fun_prop)
      intro t; exact (add_pos_of_pos_of_nonneg he (abs_nonneg _)).ne'
    have hc' := hc.log (fun t => (base_pos d e (t-θ)).ne')
    exact Real.continuous_exp.comp (continuous_const.mul (hc'.sub continuous_const))
  have hf : IntegrableOn f (Icc a b) volume := hcont.integrableOn_Icc
  have hl (t : ℝ) (ht : t∈Icc a b) := exp_log_ratio_bound hd he hR (abs_le_max_end (θ:=θ) ht) hβ.le
  refine ⟨l,Real.log_nonneg (base_ge_one _ _ _),fun t ht => sub_nonneg.mp (hl t ht).1,hf,?_⟩
  change (∫ t in Icc a b, f t) ≤ _
  by_cases h : L≤e ∨ ∀ t∈Icc a b,L≤|t-θ|
  · have hh (t : ℝ) (ht : t∈Icc a b) : f t ≤ 2^β := by
      refine (hl t ht).2.trans (Real.rpow_le_rpow (by positivity) ?_ hβ.le)
      apply (div_le_iff₀ (by positivity : 0<e+|t-θ|)).mpr
      have hR' := max_end_le (θ:=θ) ht
      rcases h with h|h
      · linarith [abs_nonneg (t-θ)]
      · linarith [h t ht]
    have hi := setIntegral_mono_on hf (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hh
    rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul] at hi
    refine hi.trans ?_
    unfold localC
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hL.le |>.trans_eq (by ring)
  · push_neg at h
    obtain ⟨t0,ht0,hsmall⟩ := h.2
    have hR' : R≤2*L := by
      have hm := max_end_le (θ:=θ) ht0
      linarith
    have hsub : Icc a b ⊆ Icc (θ-2*L) (θ+2*L) := by
      intro t ht
      have hh := abs_le.mp ((abs_le_max_end (θ:=θ) ht).trans hR')
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    obtain ⟨hi,hint⟩ := power_bound hL h1 hsub
    have hmajor : ∀ᵐ t ∂(volume : Measure ℝ), t∈Icc a b →
        f t ≤ (3*L)^β*|t-θ|^(-β) := by
      filter_upwards [volume.ae_ne θ] with t ht htI
      have hp : 0 < |t-θ| := abs_pos.mpr (sub_ne_zero.mpr ht)
      refine (hl t htI).2.trans ?_
      calc
        ((e+R)/(e+|t-θ|))^β ≤ ((3*L)/|t-θ|)^β := by
          apply Real.rpow_le_rpow (by positivity) _ hβ.le
          exact (div_le_div_of_nonneg_right (by linarith [h.1]) (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) hp (by linarith))
        _ = _ := by rw [Real.div_rpow (by positivity) hp.le,Real.rpow_neg hp.le]; ring
    have hh := setIntegral_mono_on_ae hf (hi.const_mul ((3*L)^β)) measurableSet_Icc hmajor
    rw [integral_const_mul] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (by positivity) _)).trans ?_)
    have hp : 0<3*L := by positivity
    have hpow : (2*L)^(1-β) ≤ (3*L)^(1-β) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    calc (3*L)^β*(2*(2*L)^(1-β)/(1-β)) ≤
        (3*L)^β*(2*(3*L)^(1-β)/(1-β)) := by gcongr
      _ = 6/(1-β)*L := by
        calc _ = 2/(1-β)*((3*L)^β*(3*L)^(1-β)) := by ring
          _ = _ := by rw [← Real.rpow_add hp,show β+(1-β)=1 by ring,Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le

end AV
