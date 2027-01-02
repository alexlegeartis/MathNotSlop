import Pullback

noncomputable section
open Set Polynomial
open scoped Polynomial
namespace HB

theorem nonconstant_ne {f : RF} (hf : 0<dgr f) (c : ℚ) : f≠RatFunc.C c := by
  intro h; rw [h,dgr_C] at hf; omega

theorem ne_one_of_deg {f : RF} (hf : 0<dgr f) : f≠1 := by simpa using nonconstant_ne hf 1
theorem ne_two_of_deg {f : RF} (hf : 0<dgr f) : f≠2 := by simpa using nonconstant_ne hf 2
theorem ne_zero_of_deg {f : RF} (hf : 0<dgr f) : f≠0 := by simpa using nonconstant_ne hf 0

theorem rd_R (dl : DerivativeLaw) {f : RF} (hf : 0<dgr f) :
    rd (R f)=2*om f*R f := by
  have h1 := sub_ne_zero.mpr (ne_one_of_deg hf)
  have h2 := sub_ne_zero.mpr (ne_two_of_deg hf)
  have h0 := ne_zero_of_deg hf
  have hC : rd (1:RF)=0 := by simpa using dl.const 1
  unfold R om F
  rw [dl.sub,pow_two,dl.mul,dl.inv _ h1,dl.sub,hC,sub_zero]
  field_simp [h1,h2,h0]
  ring

theorem R_pole (ev : EvalLaw) {f : RF} {z : Sphere} (h : sphereVal f z=none) :
    sphereVal (R f) z=some 1 := by
  have h' : sphereVal (f-1) z=none := by simpa using ev.subConstPole f z 1 h
  have h0 := ev.invPole _ _ h'
  have hsq := ev.mul _ _ z 0 0 h0 h0
  have h1 : sphereVal (1:RF) z=some 1 := by simpa using sphere_C 1 z
  have hs := ev.sub _ _ z 1 (0*0) h1 hsq
  simpa [R,pow_two] using hs

theorem R_value (ev : EvalLaw) {f : RF} {z : Sphere} {u : ℂ}
    (hu : u≠1) (h : sphereVal f z=some u) :
    sphereVal (R f) z=some (1-((u-1)⁻¹)^2) := by
  have h1 : sphereVal (1:RF) z=some 1 := by simpa using sphere_C 1 z
  have hsub := ev.sub f 1 z u 1 h h1
  have hInv := ev.inv (f-1) z (u-1) hsub (sub_ne_zero.mpr hu)
  have hsq := ev.mul _ _ z _ _ hInv hInv
  simpa [R,pow_two] using ev.sub _ _ z _ _ h1 hsq

theorem R_nonzero {f : RF} (ev : EvalLaw) {z : Sphere} (h : sphereVal f z=none) : R f≠0 := by
  intro e
  have h1 := R_pole ev h
  rw [e] at h1
  have h0 : sphereVal (0:RF) z=some 0 := by simpa using sphere_C 0 z
  rw [h0] at h1
  exact zero_ne_one (Option.some.inj h1)

theorem product_or_ratio (dl : DerivativeLaw) (ev : EvalLaw) {f g : RF}
    (hf : 0<dgr f) (hg : 0<dgr g) {z : Sphere}
    (hx : sphereVal f z=none) (hy : sphereVal g z=none)
    (hs : om f=om g ∨ om f= -om g) :
    R f=R g ∨ R f*R g=1 := by
  have hxR := R_pole ev hx
  have hyR := R_pole ev hy
  have hgn := R_nonzero ev hy
  rcases hs with he|he
  · have H : rd (R f*(R g)⁻¹)=0 := by
      rw [dl.mul,dl.inv _ hgn,rd_R dl hf,rd_R dl hg,he]
      field_simp [hgn]; ring
    obtain ⟨c,hc⟩ := dl.kernel _ H
    have hI := ev.inv _ z 1 hyR one_ne_zero
    have hV := ev.mul _ _ z 1 (1:ℂ)⁻¹ hxR hI
    rw [hc,sphere_C] at hV
    have hC : (c:ℂ)=1 := by simpa using Option.some.inj hV
    have hC' : c=1 := by exact_mod_cast hC
    rw [hC',map_one] at hc
    left
    calc
      R f = (R f*(R g)⁻¹)*R g := by field_simp [hgn]
      _ = R g := by rw [hc,one_mul]
  · have H : rd (R f*R g)=0 := by
      rw [dl.mul,rd_R dl hf,rd_R dl hg,he]
      ring
    obtain ⟨c,hc⟩ := dl.kernel _ H
    have hV := ev.mul _ _ z 1 1 hxR hyR
    rw [hc,sphere_C] at hV
    have hC : (c:ℂ)=1 := by simpa using Option.some.inj hV
    have hC' : c=1 := by exact_mod_cast hC
    right; simpa [hC'] using hc

def rReal (x : ℝ) : ℝ := 1-((x-1)⁻¹)^2

theorem rReal_bounds {x : ℝ} (hx : 2<x) : 0<rReal x ∧ rReal x<1 := by
  have h1 : 0<x-1 := by linarith
  have h2 : (x-1)⁻¹<1 := by
    exact (inv_lt_one₀ h1).mpr (by linarith)
  have h3 : 0<(x-1)⁻¹ := inv_pos.mpr h1
  unfold rReal
  constructor <;> nlinarith [mul_pos h3 (sub_pos.mpr h2),sq_pos_of_pos h3]

theorem rReal_inj {x y : ℝ} (hx : 2<x) (hy : 2<y)
    (he : rReal x=rReal y) : x=y := by
  have hx1 : 0<(x-1)⁻¹ := inv_pos.mpr (by linarith)
  have hy1 : 0<(y-1)⁻¹ := inv_pos.mpr (by linarith)
  have h : ((x-1)⁻¹)^2=((y-1)⁻¹)^2 := by unfold rReal at he; linarith
  have h' : (x-1)⁻¹=(y-1)⁻¹ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h'|h'
    · exact h'
    · linarith
  have h'' := inv_injective h'
  linarith

theorem product_ratio_refute (ev : EvalLaw) {f g : RF} {w : Sphere}
    {U V : ℕ} (hU : 3≤U) (hV : 3≤V)
    (hx : sphereVal f w=some (U:ℂ)) (hy : sphereVal g w=some (V:ℂ))
    (h : R f=R g ∨ R f*R g=1) : U=V := by
  have hu : (2:ℝ)<U := by exact_mod_cast (show 2<U by omega)
  have hv : (2:ℝ)<V := by exact_mod_cast (show 2<V by omega)
  have hU1 : (U:ℂ)≠1 := by exact_mod_cast (show U≠1 by omega)
  have hV1 : (V:ℂ)≠1 := by exact_mod_cast (show V≠1 by omega)
  have hx' := R_value ev hU1 hx
  have hy' := R_value ev hV1 hy
  have hx'' : sphereVal (R f) w=some ((rReal U:ℝ):ℂ) := by simpa [rReal] using hx'
  have hy'' : sphereVal (R g) w=some ((rReal V:ℝ):ℂ) := by simpa [rReal] using hy'
  rcases h with he|he
  · rw [he,hy''] at hx''
    have H : (rReal (U:ℝ):ℂ)=(rReal (V:ℝ):ℂ) := Option.some.inj hx''.symm
    have E : rReal (U:ℝ)=rReal (V:ℝ) := by exact_mod_cast H
    exact_mod_cast (rReal_inj hu hv E)
  · have hs := ev.mul _ _ w _ _ hx'' hy''
    have h1 : sphereVal (1:RF) w=some 1 := by simpa using sphere_C 1 w
    rw [he,h1] at hs
    have H : (rReal (U:ℝ):ℂ)*(rReal (V:ℝ):ℂ)=1 := (Option.some.inj hs).symm
    have E : rReal (U:ℝ)*rReal (V:ℝ)=1 := by exact_mod_cast H
    obtain ⟨hU0,hU'⟩ := rReal_bounds hu
    obtain ⟨hV0,hV'⟩ := rReal_bounds hv
    have H := mul_lt_mul_of_pos_right hU' hV0
    rw [E,one_mul] at H
    linarith
end HB
