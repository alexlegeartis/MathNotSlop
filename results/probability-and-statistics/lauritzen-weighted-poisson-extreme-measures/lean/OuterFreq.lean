import PhaseBounds
import OuterTrig
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Lauritzen

-- A phase shift whose size is at least 1/4 but never leaves [-π,π].
-- This works simultaneously in the middle and high frequency ranges.
lemma phase_shift_exists {h m:ℕ} (hm:8*(h+1)≤m) {u:ℝ} (hu:1≤(m:ℝ)* |u|) (hπ:|u|≤Real.pi) :
    ∃ k:ℕ, h+k≤m ∧ (m:ℝ)/2≤((m-(h+k):ℕ):ℝ) ∧ trigC/16≤1-Real.cos ((k:ℝ)*u) := by
  have hu0:0 < |u|:=by
    by_contra! hbad
    have H:=abs_nonneg u
    have H' : |u|=0 := by linarith
    rw [H'] at hu
    norm_num at hu
  let k := ⌈1/(4* |u|)⌉₊
  have hz : 0<1/(4* |u|) := by positivity
  have hkle : 1/(4* |u|)≤(k:ℝ):=Nat.le_ceil _
  have hkup : (k:ℝ)<1/(4* |u|)+1 := Nat.ceil_lt_add_one hz.le
  have hm4 : 1/(4* |u|)≤(m:ℝ)/4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hk4 : (k:ℝ)<(m:ℝ)/4+1:=hkup.trans_le (by linarith)
  have hmR : (8:ℝ)*((h:ℝ)+1)≤(m:ℝ) := by exact_mod_cast hm
  have hh : h+k≤m:=by exact_mod_cast (show (h:ℝ)+(k:ℝ)≤(m:ℝ) by linarith)
  have hdiff : (m:ℝ)/2≤((m-(h+k):ℕ):ℝ) := by rw [Nat.cast_sub hh,Nat.cast_add]; linarith
  have hp : (1:ℝ)/4≤(k:ℝ)* |u|:=by
    have H:=mul_le_mul_of_nonneg_right hkle hu0.le
    have He : (1/(4* |u|))* |u|=1/4:=by field_simp [hu0.ne']
    linarith
  have hpp : (k:ℝ)* |u|≤Real.pi := by
    by_cases H:(1:ℝ)/4≤|u|
    · have he:k≤1:=Nat.ceil_le.mpr (by rw [Nat.cast_one,div_le_iff₀ (by positivity)]; linarith)
      have he' : (k:ℝ)≤1:=by exact_mod_cast he
      exact (mul_le_mul_of_nonneg_right he' hu0.le).trans (by simpa using hπ)
    · have H' := mul_lt_mul_of_pos_right hkup hu0
      have He : (1/(4* |u|)+1)* |u|=1/4+ |u|:=by field_simp [hu0.ne'] <;> ring
      rw [He] at H'; linarith [Real.pi_gt_three]
  have hhabs : |(k:ℝ)*u|=(k:ℝ)* |u|:=by rw [abs_mul,abs_of_nonneg (by positivity : 0≤(k:ℝ))]
  have H := trig_quadratic (u:=(k:ℝ)*u) (by rwa [hhabs])
  have hs : (1:ℝ)/16≤((k:ℝ)*u)^2:=by
    have H' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hp 2
    rw [←hhabs,sq_abs] at H'; norm_num at H'; linarith
  exact ⟨k,hh,hdiff,(show trigC/16≤trigC*((k:ℝ)*u)^2 from by nlinarith [mul_le_mul_of_nonneg_left hs trigC_pos.le]).trans H⟩

-- All outer frequencies have linear-in-effective-block attenuation.
lemma phase_outer {q:ℝ} (hq:0≤q) {h n:ℕ} (hm:8*(h+1)≤effective q n) (u:ℝ)
    (hu:1≤(effective q n:ℝ)* |u|) (hπ:|u|≤Real.pi) :
    (trigC/256)*(effective q n:ℝ)≤phaseLoss q h n u := by
  let m:=effective q n
  obtain ⟨k,hk,hcard,hloss⟩:=phase_shift_exists hm hu hπ
  have H:=OuterTrig.block h m k u (trigC/16) hk hloss
  have H' : (trigC/128)*(m:ℝ)≤∑ i∈Ico h m,(1-Real.cos (((i+1:ℕ):ℝ)*u)) := by
    nlinarith [mul_le_mul_of_nonneg_right hcard (show 0≤trigC/16 from div_nonneg trigC_pos.le (by norm_num))]
  have Hsum : (1/2:ℝ)*(∑ i∈Ico h m,(1-Real.cos (((i+1:ℕ):ℝ)*u)))≤phaseLoss q h m u := by
    unfold phaseLoss; rw [mul_sum]; apply sum_le_sum; intro i hi
    exact mul_le_mul_of_nonneg_right (effective_weight hq (show i+1≤m from (mem_Ico.mp hi).2)) (sub_nonneg.mpr (Real.cos_le_one _))
  exact (by nlinarith : (trigC/256)*(m:ℝ)≤phaseLoss q h m u).trans (phase_prefix_le hq (effective_le q n) u)

-- Explicit upper envelope of σ times the *outer* characteristic norm, usable
-- even when q tends to infinity arbitrarily quickly.
def tailC : ℝ := trigC/256
lemma tailC_pos : 0<tailC:=by unfold tailC; linarith [trigC_pos]
lemma phase_outer_large {q:ℝ} (hq:1≤q) {h n:ℕ} (hm:8*(h+1)≤n) (u:ℝ)
    (hu:1≤(n:ℝ)* |u|) (hπ:|u|≤Real.pi) :
    tailC*max (n:ℝ) (q^(n-1)/(n:ℝ)^2)≤phaseLoss q h n u := by
  have he:effective q n=n:=effective_eq hq n
  have H1:=phase_outer (show 0≤q by linarith) (h:=h) (n:=n) (by rwa [he]) u (by rwa [he]) hπ
  rw [he] at H1
  have H2:=phase_lastpair hq (h:=h) (n:=n) (by omega) u hπ
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hu' : 1/(n:ℝ)≤|u| := (div_le_iff₀ hnR).mpr (by linarith)
  have hu2 : 1/(n:ℝ)^2≤u^2:=by
    have H:=pow_le_pow_left₀ (by positivity : 0≤1/(n:ℝ)) hu' 2
    rw [div_pow,one_pow,sq_abs] at H; exact H
  have H3 : tailC*(q^(n-1)/(n:ℝ)^2)≤phaseLoss q h n u := by
    have Hq : 0≤q^(n-1):=by positivity
    have Hmul:=mul_le_mul_of_nonneg_left hu2 (mul_nonneg (show 0≤trigC/2 from div_nonneg trigC_pos.le (by norm_num)) Hq)
    calc
      _ = (trigC/256)*q^(n-1)*(1/(n:ℝ)^2) := by unfold tailC; ring
      _ ≤ (trigC/2)*q^(n-1)*(1/(n:ℝ)^2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [trigC_pos]) Hq) (by positivity)
      _ ≤ _ := Hmul.trans H2
  rw [mul_max_of_nonneg _ _ tailC_pos.le]
  exact max_le H1 H3

end Lauritzen
