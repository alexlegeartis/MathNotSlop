import Endpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
namespace BN
open Polynomial Set

noncomputable def c : ℝ := 2*Real.pi
noncomputable def tN (n : Nat) : ℝ := c/n
noncomputable def aN (n : Nat) : ℝ := 1-tN n
noncomputable def θN (n : Nat) : ℝ := Real.pi-tN n
noncomputable def leftN (n : Nat) : ℝ := -Real.cos (tN n)
noncomputable def rightN (n : Nat) : ℝ := -Real.cos (3*Real.pi/n)
noncomputable def dN (n : Nat) : ℝ := (D (aN n)).eval (leftN n)
noncomputable def rN (n : Nat) : ℝ := (1-aN n^2)/((n:ℝ)*dN n)

theorem c_bounds : (6.28:ℝ)<c ∧ c<6.3 := by unfold c; constructor <;> linarith [Real.pi_gt_d2,Real.pi_lt_d2]

theorem tN_bounds (n : Nat) (hn : 100000≤n) : 0<tN n ∧ tN n≤(1/10000:ℝ) := by
  have hn' : (100000:ℝ)≤n := by exact_mod_cast hn
  have hpos : (0:ℝ)<n := by linarith
  unfold tN
  exact ⟨div_pos (by linarith [c_bounds.1]) hpos,(div_le_iff₀ hpos).mpr (by linarith [c_bounds.2])⟩

theorem aN_bounds (n : Nat) (hn : 100000≤n) : 0≤aN n ∧ aN n<1 := by
  unfold aN
  constructor <;> linarith [(tN_bounds n hn).1,(tN_bounds n hn).2]

theorem n_tN (n : Nat) (hn : 100000≤n) : (n:ℝ)*tN n=c := by
  have hn0 : (n:ℝ)≠0 := by positivity
  unfold tN
  field_simp

theorem θN_ev (n : Nat) (hn : 100000≤n) : 0<Real.sin (θN n) ∧
    Real.sin ((n:ℝ)*θN n)=0 ∧ Real.cos ((n:ℝ)*θN n)=signN n ∧
    Real.cos (θN n)=leftN n := by
  have H := tN_bounds n hn
  have hθ : 0<θN n ∧ θN n<Real.pi := by
    unfold θN
    constructor <;> linarith [H.1,H.2,Real.pi_gt_three]
  have htt : (n:ℝ)*θN n=(n:ℝ)*Real.pi-2*Real.pi := by
    unfold θN; rw [mul_sub,n_tN n hn,c]
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2, ?_, ?_, ?_⟩
  · rw [htt,Real.sin_nat_mul_pi_sub,Real.sin_two_pi,mul_zero,neg_zero]
  · rw [htt,Real.cos_nat_mul_pi_sub,Real.cos_two_pi,mul_one,signN]
  · exact Real.cos_pi_sub _

theorem sin_small (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤(1/10000:ℝ)) :
    (9999/10000:ℝ)*t≤Real.sin t := by
  have hs := Real.sin_ge_sub_cube ht₀
  have hsq : t^2≤(1/10000:ℝ)^2 := pow_le_pow_left₀ ht₀ ht₁ 2
  have hm := mul_le_mul_of_nonneg_right hsq ht₀
  nlinarith

theorem one_sub_cos_small (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤(1/10000:ℝ)) :
    (999/2000:ℝ)*t^2≤1-Real.cos t ∧ 1-Real.cos t≤t^2/2 := by
  have he : 1-Real.cos t=2*(Real.sin (t/2))^2 := by
    have H := Real.cos_two_mul' (t/2)
    rw [show 2*(t/2)=t by ring] at H
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  have hb : 0≤t/2 := by linarith
  have h1 := sin_small (t/2) hb (by linarith)
  have h2 := Real.sin_le hb
  have hsin : 0≤Real.sin (t/2) := le_trans (by positivity) h1
  have l := pow_le_pow_left₀ (show 0≤(9999/10000:ℝ)*(t/2) by positivity) h1 2
  have u := pow_le_pow_left₀ hsin h2 2
  rw [he]
  constructor <;> nlinarith [sq_nonneg t]

theorem dN_bounds (n : Nat) (hn : 100000≤n) :
    (0:ℝ)<dN n ∧ (1998/1000:ℝ)*(tN n)^2≤dN n ∧ dN n≤2*(tN n)^2 := by
  let t := tN n
  let a := aN n
  have ha : a=1-t := rfl
  have ht := tN_bounds n hn
  have h0 : 0<t := ht.1
  have h1 : t≤(1/10000:ℝ) := ht.2
  have an := aN_bounds n hn
  have hapos : 0≤a := an.1
  have hale : a≤1 := an.2.le
  have he : dN n=t^2+2*a*(1-Real.cos t) := by
    rw [dN,D_eval,leftN]
    change 1+a^2+2*a*(-Real.cos t)=_
    rw [ha]; ring
  have hc := one_sub_cos_small t h0.le h1
  have han : (9999/10000:ℝ)≤a := by rw [ha]; linarith
  have l := mul_le_mul_of_nonneg_left hc.1 (show 0≤2*a by positivity)
  have l' := mul_le_mul_of_nonneg_right han (sq_nonneg t)
  have u := mul_le_mul_of_nonneg_left hc.2 (show 0≤2*a by positivity)
  have u' := mul_le_mul_of_nonneg_right hale (sq_nonneg t)
  have hp : 0<t^2 := pow_pos h0 2
  change _ ∧ _*t^2≤_ ∧ _≤2*t^2
  rw [he]
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem rN_bounds (n : Nat) (hn : 100000≤n) :
    (158/1000:ℝ)≤rN n ∧ rN n≤(160/1000:ℝ) := by
  let t := tN n
  let a := aN n
  let d := dN n
  have h0 : 0<t := (tN_bounds n hn).1
  have h1 : t≤(1/10000:ℝ) := (tN_bounds n hn).2
  have hdpos : 0<d := (dN_bounds n hn).1
  have hdlo : (1998/1000:ℝ)*t^2≤d := (dN_bounds n hn).2.1
  have hdhi : d≤2*t^2 := (dN_bounds n hn).2.2
  have hnt : (n:ℝ)*t=c := n_tN n hn
  have hn' : (0:ℝ)<n := by positivity
  have hc : 0<c := by linarith [c_bounds.1]
  have htd : 0<(n:ℝ)*d := mul_pos hn' hdpos
  have he : 1-a^2=(2-t)*t := by change 1-(1-t)^2=_; ring
  change _≤ (1-a^2)/((n:ℝ)*d) ∧ (1-a^2)/((n:ℝ)*d)≤_
  rw [le_div_iff₀ htd,div_le_iff₀ htd,he]
  constructor
  · have H := mul_le_mul_of_nonneg_left hdhi hn'.le
    rw [show (n:ℝ)*(2*t^2)=2*((n:ℝ)*t)*t by ring,hnt] at H
    have H' := mul_le_mul_of_nonneg_right c_bounds.2.le h0.le
    have H'' := mul_le_mul_of_nonneg_right h1 h0.le
    nlinarith
  · have H := mul_le_mul_of_nonneg_left hdlo hn'.le
    rw [show (n:ℝ)*((1998/1000:ℝ)*t^2)=(1998/1000:ℝ)*((n:ℝ)*t)*t by ring,hnt] at H
    have H' := mul_le_mul_of_nonneg_right c_bounds.1.le h0.le
    nlinarith [sq_nonneg t]

theorem errN_small (n : Nat) (hn : 100000≤n) : err n (aN n)≤(1/1000:ℝ) := by
  let a := aN n
  let t := tN n
  have ha : 0≤a := (aN_bounds n hn).1
  have ha1 : a≤1 := (aN_bounds n hn).2.le
  have ht := Real.add_one_le_exp (-t)
  have H : a≤Real.exp (-t) := by change 1-t≤_; linarith
  have hp := pow_le_pow_left₀ ha H (2*n)
  rw [←Real.exp_nat_mul,show ((2*n:Nat):ℝ)*(-t)=-2*((n:ℝ)*t) by push_cast; ring,
    n_tN n hn] at hp
  have H₀ : Real.exp (-2*c)≤Real.exp (-12) := Real.exp_le_exp.mpr (by linarith [c_bounds.1])
  have H₁ : Real.exp (-12)≤(1/4096:ℝ) := by
    rw [Real.exp_neg]
    apply inv_le_of_inv_le₀ (by norm_num)
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 12
    rw [←Real.exp_nat_mul] at h
    norm_num at h
    simpa using h
  have ha_pow := (hp.trans H₀).trans H₁
  change (1+a)*a^(2*n)≤_
  calc
    _ ≤ 2*a^(2*n) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha _)
    _ ≤ 2*(1/4096:ℝ) := mul_le_mul_of_nonneg_left ha_pow (by norm_num)
    _ ≤ _ := by norm_num

#print axioms rN_bounds
#print axioms errN_small
end BN
