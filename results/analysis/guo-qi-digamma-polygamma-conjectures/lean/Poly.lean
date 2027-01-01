import Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open Set Filter Topology
namespace GuoQi
noncomputable section
set_option backward.isDefEq.respectTransparency false

def G (j : ℕ) (u : ℝ) : ℝ := S j (u^2)+(j:ℝ)*(u^2-1)*S (j+1) u

def G1 (j : ℕ) (u : ℝ) : ℝ := (j:ℝ)*(2*u*(S (j+1) u - S (j+1) (u^2))-(j+1:ℕ)*(u^2-1)*S (j+2) u)

lemma dG {j : ℕ} (hj : 2 ≤ j) {u : ℝ} (hu : 0 < u) : HasDerivAt (G j) (G1 j u) u := by
  have A := (dS (by omega : 1<j) (x:=u^2) (by positivity)).comp u ((hasDerivAt_id' u).pow 2)
  have B := (((hasDerivAt_id' u).pow 2).sub_const 1).const_mul (j:ℝ)
  have C := dS (by omega : 1<j+1) hu
  have E := A.add (B.mul C)
  simp only [Function.comp_def, id_eq, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at E
  have E' : HasDerivAt (G j) (-(j:ℝ)*S (j+1) (u^2)*(2*u)+((j:ℝ)*(2*u)*S (j+1) u+(j:ℝ)*(u^2-1)*(-((j:ℝ)+1)*S (j+2) u))) u := E
  convert E' using 1 <;> unfold G1 <;> push_cast <;> ring

lemma bern {u : ℝ} (hu : 0 < u) {j : ℕ} (hj : 2 ≤ j) :
    2*(1-(u^j)⁻¹) ≤ (j:ℝ)*(1-(u^2)⁻¹) := by
  have H : (2:ℝ)≤j := by exact_mod_cast hj
  have hjr : 1 ≤ (j:ℝ)/2 := by linarith
  have H2 : 0 ≤ (u^2)⁻¹ := by positivity
  have h := one_add_mul_self_le_rpow_one_add (s := (u^2)⁻¹-1) (p := (j:ℝ)/2) (by linarith) hjr
  rw [show 1+((u^2)⁻¹-1)=(u^2)⁻¹ by ring] at h
  have E : (((u^2)⁻¹:ℝ))^((j:ℝ)/2) = (u^j)⁻¹ := by
    rw [← inv_pow, ← Real.rpow_natCast (u⁻¹) 2, ← Real.rpow_mul (by positivity : 0 ≤ u⁻¹), show ((2:ℕ):ℝ)*((j:ℝ)/2)=j by ring, Real.rpow_natCast, inv_pow]
  rw [E] at h
  linarith

lemma normalized_comparison {j : ℕ} (hj : 2 ≤ j)
    (scale : StrictAntiOn (fun t => t^(j+1)*S (j+2) t) (Ioi 0))
    {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) : G1 j u < 0 := by
  let C := ((j:ℝ)+1)/(j:ℝ)*S (j+2) u*u^(j+1)
  let F : ℝ → ℝ := fun t => S (j+1) t - C*term j 0 t
  have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
  have hF : ∀ t : ℝ, 0<t → HasDerivAt F
      (((j:ℝ)+1)*((u^(j+1)*S (j+2) u)-(t^(j+1)*S (j+2) t))/(t^(j+1))) t := by
    intro t ht
    have H := (dS (by omega : 1<j+1) ht).sub ((dTerm j 0 ht).const_mul C)
    have heq : -(↑(j+1):ℝ)*S (j+2) t - C * (-(j:ℝ)*term (j+1) 0 t) =
      ((j:ℝ)+1)*(u^(j+1)*S (j+2) u-t^(j+1)*S (j+2) t)/t^(j+1) := by
      simp [C,term]; field_simp [hj0.ne',ht.ne'] <;> ring
    rw [heq] at H
    exact H
  have hde : F u < F (u^2) := by
    by_cases h : 1<u
    · have hlt : u < u^2 := by nlinarith
      apply strictMonoOn_of_deriv_pos (convex_Icc u (u^2)) (fun t ht => (hF t (hu.trans_le ht.1)).continuousAt.continuousWithinAt) ?_ (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
      intro t ht
      rw [interior_Icc] at ht
      rw [(hF t (hu.trans ht.1)).deriv]
      exact div_pos (mul_pos (by positivity) (sub_pos.mpr (scale hu (hu.trans ht.1) ht.1))) (pow_pos (hu.trans ht.1) _)
    · have hlt1 : u<1 := lt_of_le_of_ne (le_of_not_gt h) hne
      have hlt : u^2 < u := by nlinarith
      have hu2 : 0<u^2 := by positivity
      apply strictAntiOn_of_deriv_neg (convex_Icc (u^2) u) (fun t ht => (hF t (hu2.trans_le ht.1)).continuousAt.continuousWithinAt) ?_ (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
      intro t ht
      rw [interior_Icc] at ht
      rw [(hF t (hu2.trans ht.1)).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (scale (hu2.trans ht.1) hu ht.2))) (pow_pos (hu2.trans ht.1) _)
  have e1 : C*term j 0 u = ((j:ℝ)+1)/(j:ℝ)*S (j+2) u*u := by
    simp [C,term,pow_succ]; field_simp [hu.ne'] <;> ring
  have e2 : C*term j 0 (u^2) = ((j:ℝ)+1)/(j:ℝ)*S (j+2) u*u*(u^j)⁻¹ := by
    have P : (u^2)^j = u^j*u^j := by rw [pow_two u,mul_pow]
    simp [C,term,pow_succ,P, pow_ne_zero _ hu.ne']; field_simp [hu.ne'] <;> ring
  dsimp [F] at hde
  rw [e1,e2] at hde
  have hp := S_pos (by omega : 1<j+2) hu
  have A : S (j+1) u-S (j+1) (u^2) < ((j:ℝ)+1)/(j:ℝ)*S (j+2) u*u*(1-(u^j)⁻¹) := by linarith
  have B := mul_lt_mul_of_pos_left A (show 0<2*u by positivity)
  have D := mul_le_mul_of_nonneg_left (bern hu hj) (show 0 ≤ (((j:ℝ)+1)/(j:ℝ)*S (j+2) u*u^2) by positivity)
  have E : (((j:ℝ)+1)/(j:ℝ)*S (j+2) u*u^2) * ((j:ℝ)*(1-(u^2)⁻¹)) = ((j:ℝ)+1)*(u^2-1)*S (j+2) u := by
    field_simp [hj0.ne',hu.ne'] <;> ring
  rw [E] at D
  unfold G1
  push_cast
  apply mul_neg_of_pos_of_neg hj0
  nlinarith

lemma G_strictAnti {j : ℕ} (hj : 2 ≤ j)
    (scale : StrictAntiOn (fun t => t^(j+1)*S (j+2) t) (Ioi 0)) : StrictAntiOn (G j) (Ioi 0) := by
  have left : StrictAntiOn (G j) (Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    · intro u hu; exact (dG hj hu.1).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Ioc] at hu
      rw [(dG hj hu.1).deriv]; exact normalized_comparison hj scale hu.1 hu.2.ne
  have right : StrictAntiOn (G j) (Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 1)
    · intro u hu; exact (dG hj (by linarith [show 1 ≤ u from hu])).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Ici] at hu
      have huu : 0<u := by linarith [show 1<u from hu]
      rw [(dG hj huu).deriv]; exact normalized_comparison hj scale huu (show 1<u from hu).ne'
  intro x hx y hy hxy
  change 0<x at hx
  change 0<y at hy
  by_cases h : y≤1
  · exact left ⟨hx,hxy.le.trans h⟩ ⟨hy,h⟩ hxy
  by_cases h' : 1≤x
  · exact right h' (h'.trans hxy.le) hxy
  have hx1 : x<1 := lt_of_not_ge h'
  have hy1 : 1<y := lt_of_not_ge h
  exact (right (show (1:ℝ)∈Ici 1 by simp) hy1.le hy1).trans (left ⟨hx,hx1.le⟩ ⟨by norm_num,le_refl 1⟩ hx1)
end
end GuoQi
