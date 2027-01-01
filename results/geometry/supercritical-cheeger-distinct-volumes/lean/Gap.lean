import Low
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

/-- V-2320 elementary strict-convexity gap: no differentiation of the quotient. -/
theorem affine_gap {p a b v k t q : ℝ} (hp : 1 < p) (ha : 0 ≤ a)
    (hav : a < v) (hvb : v < b) (hq : 0 < q)
    (h₁ : q * a ^ p ≤ k*a+t) (h₂ : q * b ^ p ≤ k*b+t) :
    q * v ^ p < k*v+t := by
  let x := (b-v)/(b-a)
  let y := (v-a)/(b-a)
  have hab := hav.trans hvb
  have hd := sub_pos.mpr hab
  have hx : 0 < x := div_pos (sub_pos.mpr hvb) hd
  have hy : 0 < y := div_pos (sub_pos.mpr hav) hd
  have hxy : x+y=1 := by unfold x y; field_simp [hd.ne']; ring
  have hv : x*a+y*b=v := by unfold x y; field_simp [hd.ne']; ring
  have hc := (strictConvexOn_rpow hp).2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from ha.trans hab.le) hab.ne hx hy hxy
  simp only [smul_eq_mul, hv] at hc
  calc
    _ < q*(x*a^p+y*b^p) := mul_lt_mul_of_pos_left hc hq
    _ = x*(q*a^p)+y*(q*b^p) := by ring
    _ ≤ x*(k*a+t)+y*(k*b+t) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hx.le) (mul_le_mul_of_nonneg_left h₂ hy.le)
    _ = k*(x*a+y*b)+(x+y)*t := by ring
    _ = _ := by rw [hv,hxy,one_mul]

lemma endpoint_equal_energy (h0 : MinF Ω kappa E0) (h1 : MinF Ω kappa E1) :
    energy kappa E0=energy kappa E1 := le_antisymm (h0.2 E1 h1.1) (h1.2 E0 h0.1)
lemma no_intermediate (priorI : IsoInput) (h0 : MinF Ω kappa E0) (h1 : MinF Ω kappa E1)
    {p : ℝ} (hp : 1<p) {E : Set Point} (hE : Cheeger Ω p E) :
    area E≤V0 ∨ V1≤area E := by
  by_contra! h
  let q := ratio p E
  let t := energy kappa E0
  have hq : 0<q := ratio_pos priorI hE.1
  have h0p : q*V0^p≤perimeter E0 := (le_div_iff₀ (Real.rpow_pos_of_pos (area_pos h0.1) _)).mp (hE.2 E0 h0.1)
  have h1p : q*V1^p≤perimeter E1 := (le_div_iff₀ (Real.rpow_pos_of_pos (area_pos h1.1) _)).mp (hE.2 E1 h1.1)
  have h01 : perimeter E0=kappa*V0+t := by unfold t energy V0; ring
  have h11 : perimeter E1=kappa*V1+t := by
    have H := endpoint_equal_energy h0 h1
    unfold t energy V1 at *
    linarith
  rw [h01] at h0p
  rw [h11] at h1p
  have hgap := affine_gap hp (area_pos h0.1).le h.1 h.2 hq h0p h1p
  have H := h0.2 E hE.1
  change t≤energy kappa E at H
  unfold energy at H
  have hqe : q*(area E)^p=perimeter E := by unfold q ratio; field_simp [(Real.rpow_pos_of_pos (area_pos hE.1) p).ne']
  rw [hqe] at hgap
  linarith
end
end CS
