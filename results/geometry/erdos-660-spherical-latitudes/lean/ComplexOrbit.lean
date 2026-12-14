import LcmOrbits
import Mathlib.Analysis.SpecialFunctions.Complex.Log
namespace OSP.Erdos660
noncomputable def cis (s : ℝ) : ℂ := Complex.exp ((s:ℂ)*Complex.I)
noncomputable def ringRoot (N : ℕ) : ℂ := cis (2*Real.pi/N)

theorem cis_ne_zero (s : ℝ) : cis s ≠ 0 := Complex.exp_ne_zero _
theorem cis_mul (s t : ℝ) : cis s * cis t = cis (s+t) := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_inv (s : ℝ) : (cis s)⁻¹ = cis (-s) := by
  simp only [cis, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

theorem cis_trace (s : ℝ) : cis s + (cis s)⁻¹ = (2 * Real.cos s : ℝ) := by
  rw [cis_inv]
  apply Complex.ext
  · simp only [cis,Complex.add_re,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
    ring
  · simp only [cis,Complex.add_im,Complex.ofReal_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg,add_neg_cancel]

theorem root_zpow (N : ℕ) (j : ℤ) :
    ringRoot N ^ j = cis (2*Real.pi*(j:ℝ)/N) := by
  simp only [ringRoot,cis,←Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem root_pow (N j : ℕ) :
    ringRoot N ^ j = cis (2*Real.pi*(j:ℝ)/N) := by
  have H := root_zpow N (j:ℤ)
  simpa only [zpow_natCast, Int.cast_natCast] using H

theorem root_period (N : ℕ) (hn : N≠0) : ringRoot N ^ N = 1 := by
  have hN : (N:ℝ)≠0 := by exact_mod_cast hn
  rw [root_pow,mul_div_cancel_right₀ _ hN]
  simpa [cis] using Complex.exp_two_pi_mul_I

theorem root_inj (N : ℕ) {i j : ℕ} (hi : i<N) (hj : j<N)
    (h : ringRoot N^i=ringRoot N^j) : i=j := by
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have HI : (i:ℝ)<N := by exact_mod_cast hi
  have HJ : (j:ℝ)<N := by exact_mod_cast hj
  rw [root_pow, root_pow] at h
  obtain ⟨k,H⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have H' := congrArg Complex.im H
  simp [Complex.mul_im, Complex.mul_re] at H'
  have Hk : (i:ℝ)-(j:ℝ)=k*(N:ℝ) := by
    field_simp [hN.ne'] at H'
    linear_combination H'
  have ki : (-1:ℝ)<(k:ℝ) ∧ (k:ℝ)<1 := by
    have Ii : (0:ℝ) ≤ (i:ℝ) := by positivity
    have Ij : (0:ℝ) ≤ (j:ℝ) := by positivity
    constructor
    · by_contra! h
      have hh := mul_le_mul_of_nonneg_right h hN.le
      linarith
    · by_contra! h
      have hh := mul_le_mul_of_nonneg_right h hN.le
      linarith
  have kl : (-1:ℤ)<k := by exact_mod_cast ki.1
  have ku : k<(1:ℤ) := by exact_mod_cast ki.2
  have kz : k=0 := by omega
  rw [kz,Int.cast_zero,zero_mul,sub_eq_zero] at Hk
  exact_mod_cast Hk

theorem actual_powerOrbit_card (N : ℕ) : (powerOrbit (ringRoot N) N).card = N :=
  powerOrbit_card _ _ (fun _ hi _ hj h => root_inj _ hi hj h)

theorem phaseTrace_cis (C A s t : ℝ) :
    phaseTrace C A (cis s) (cis t) = ((C - 2*A*Real.cos (s+t):ℝ):ℂ) := by
  rw [phaseTrace,cis_mul,cis_trace]
  push_cast
  ring

#print axioms actual_powerOrbit_card
#print axioms phaseTrace_cis
end OSP.Erdos660

namespace OSP.Erdos660
theorem phaseTrace_cross_distance (θ η R S z w : ℝ) (N : ℕ) (b a : ℤ)
    (i j : ℕ) (hR : R^2+z^2=1) (hS : S^2+w^2=1) :
    let α := θ+2*Real.pi*(b:ℝ)*i/N
    let β := η+2*Real.pi*(a:ℝ)*j/N
    phaseTrace (2-2*z*w) (R*S) (cis (θ-η)) (ringRoot N ^ (b*(i:ℤ)-a*(j:ℤ))) =
      (((R*Real.cos α-S*Real.cos β)^2+(R*Real.sin α-S*Real.sin β)^2+(z-w)^2:ℝ):ℂ) := by
  dsimp only
  rw [root_zpow,phaseTrace_cis,squared_latitude_distance _ _ _ _ _ _ hR hS]
  have He : θ - η + 2 * Real.pi * ((↑(b * (↑i:ℤ) - a * (↑j:ℤ))):ℝ) / ↑N =
      θ+2*Real.pi*(b:ℝ)*i/N-(η+2*Real.pi*(a:ℝ)*j/N) := by
    push_cast
    ring
  rw [He]

#print axioms phaseTrace_cross_distance
end OSP.Erdos660

namespace OSP.Erdos660
theorem actual_cross_subset (D : Finset ℂ) (a b d : ℕ)
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (hab : Nat.Coprime a b)
    (θ η R S z w : ℝ) (hR : R^2+z^2=1) (hS : S^2+w^2=1)
    (H : ∀ i<d*a, ∀ j<d*b,
      let α := θ+2*Real.pi*(b:ℝ)*i/↑(d*a*b)
      let β := η+2*Real.pi*(a:ℝ)*j/↑(d*a*b)
      (((R*Real.cos α-S*Real.cos β)^2+(R*Real.sin α-S*Real.sin β)^2+(z-w)^2:ℝ):ℂ) ∈ D) :
    letI := Classical.decEq ℂ
    (powerOrbit (ringRoot (d*a*b)) (d*a*b)).image
      (phaseTrace (2-2*z*w) (R*S) (cis (θ-η))) ⊆ D := by
  classical
  have HN : 0<d*a*b := Nat.mul_pos (Nat.mul_pos hd ha) hb
  apply cross_orbit_realized _ (cis_ne_zero _) a b d ha hb hd hab (root_period _ HN.ne')
  intro i hi j hj
  change phaseTrace (2-2*z*w) (R*S) (cis (θ-η)) (ringRoot (d*a*b) ^ ((b:ℤ)*(i:ℤ)-(a:ℤ)*(j:ℤ))) ∈ D
  rw [phaseTrace_cross_distance θ η R S z w (d*a*b) (b:ℤ) (a:ℤ) i j hR hS]
  exact H i hi j hj

theorem actual_cross_count (N : ℕ) (C A θ : ℝ) (hA : A≠0) :
    letI := Classical.decEq ℂ
    N≤2*((powerOrbit (ringRoot N) N).image (phaseTrace C A (cis θ))).card := by
  classical
  let S := powerOrbit (ringRoot N) N
  let T := S.image (fun z=>cis θ*z)
  have hc : T.card=N := by
    rw [Finset.card_image_of_injOn,actual_powerOrbit_card]
    intro x _ y _ h
    exact mul_left_cancel₀ (cis_ne_zero _) h
  have H := cross_trace_card T (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact mul_ne_zero (cis_ne_zero _) (pow_ne_zero _ (cis_ne_zero _)))
    (C:ℂ) (A:ℂ) (by exact_mod_cast hA)
  rw [hc] at H
  unfold phaseTrace
  simpa only [T,Finset.image_image,Function.comp_def,phaseTrace,S] using H

#print axioms actual_cross_subset
#print axioms actual_cross_count
end OSP.Erdos660
