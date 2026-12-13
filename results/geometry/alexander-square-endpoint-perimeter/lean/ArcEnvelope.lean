import ScalarEndpoint
import Mathlib.Analysis.Convex.Deriv
open Set
namespace Alexander

noncomputable def gap (R v : ℝ) := 2 * Real.arcsin (R * Real.sin (v/2))
noncomputable def gapD (R v : ℝ) :=
  R * Real.cos (v/2) / Real.sqrt (1-(R * Real.sin (v/2))^2)

theorem gap_arg {R : ℝ} (hR : R∈Ico (0:ℝ) 1) (v : ℝ) :
    |R * Real.sin (v/2)| < 1 := by
  rw [abs_mul, abs_of_nonneg hR.1]
  exact (by simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (v/2)) hR.1 :
    R * |Real.sin (v/2)| ≤ R).trans_lt hR.2

theorem gap_deriv {R : ℝ} (hR : R∈Ico (0:ℝ) 1) (v : ℝ) :
    HasDerivAt (gap R) (gapD R v) v := by
  have ha := abs_lt.mp (gap_arg hR v)
  have ht := ((hasDerivAt_id v).div_const 2).sin.const_mul R
  have h := ((Real.hasDerivAt_arcsin (ne_of_gt ha.1) ha.2.ne).comp v ht).const_mul 2
  convert! h using 1
  unfold gapD
  simp only [id_eq, one_div]
  ring

theorem gapD_deriv {R : ℝ} (hR : R∈Ico (0:ℝ) 1) (v : ℝ) :
    HasDerivAt (gapD R)
      (-(R*(1-R^2)*Real.sin (v/2))/(2*(Real.sqrt (1-(R*Real.sin (v/2))^2))^3)) v := by
  have ha := abs_lt.mp (gap_arg hR v)
  have hb : 0 < 1-(R*Real.sin (v/2))^2 := by nlinarith [mul_pos (by linarith : 0<1+R*Real.sin (v/2)) (show 0<1-R*Real.sin (v/2) by linarith)]
  have hs := Real.sqrt_pos.2 hb
  have he := Real.sq_sqrt hb.le
  have ht := ((hasDerivAt_id v).div_const 2).sin.const_mul R
  have hu := (ht.pow 2).const_sub 1
  have hd := (Real.hasDerivAt_sqrt hb.ne').comp v hu
  have h := (((hasDerivAt_id v).div_const 2).cos.const_mul R).div hd hs.ne'
  convert! h using 1
  dsimp only [id_eq, Function.comp_apply, Pi.pow_apply]
  norm_num
  have hbase : 0 < Real.sqrt (1-R^2*Real.sin (v/2)^2) := by simpa [mul_pow] using hs
  have H : -(Real.sqrt (1-R^2*Real.sin (v/2)^2))^2 + R^2*Real.cos (v/2)^2 = -(1-R^2) := by
    rw [Real.sq_sqrt (by simpa [mul_pow] using hb.le)]
    nlinarith only [congrArg (fun t : ℝ => R^2*t) (Real.sin_sq_add_cos_sq (v/2))]
  simp only [mul_pow] at *
  rw [show -(R*(1-R^2)*Real.sin (v/2)) = (R*Real.sin (v/2))*(-(1-R^2)) by ring, ← H]
  field_simp [hbase.ne']

theorem gapD_antitone {R : ℝ} (hR : R∈Ico (0:ℝ) 1) :
    AntitoneOn (gapD R) (Icc 0 (2*Real.pi)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
  · exact fun v _ => (gapD_deriv hR v).continuousAt.continuousWithinAt
  · exact fun v _ => (gapD_deriv hR v).differentiableAt.differentiableWithinAt
  · intro v hv
    have H := interior_subset hv
    rw [(gapD_deriv hR v).deriv]
    have ha := abs_lt.mp (gap_arg hR v)
    have hrad : 0 ≤ 1 - (R * Real.sin (v / 2)) ^ 2 := by nlinarith [mul_nonneg (by linarith : 0≤1+R*Real.sin (v/2)) (show 0≤1-R*Real.sin (v/2) by linarith)]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [H.1]) (by linarith [H.2]) (x := v/2)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (mul_nonneg hR.1 (by nlinarith [hR.1,hR.2])) hs)) (by positivity)

theorem gap_concave {R : ℝ} (hR : R∈Ico (0:ℝ) 1) :
    ConcaveOn ℝ (Icc 0 (2*Real.pi)) (gap R) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc ..)
  · exact fun v _ => (gap_deriv hR v).continuousAt.continuousWithinAt
  · exact fun v _ => (gap_deriv hR v).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(gap_deriv hR x).deriv,(gap_deriv hR y).deriv]
    exact gapD_antitone hR (interior_subset hx) (interior_subset hy) hxy

theorem gap_reflect (R v : ℝ) : gap R (2*Real.pi-v) = gap R v := by
  unfold gap
  rw [show (2*Real.pi-v)/2=Real.pi-v/2 by ring,Real.sin_pi_sub]

theorem gapD_reflect (R v : ℝ) : gapD R (2*Real.pi-v) = -gapD R v := by
  unfold gapD
  rw [show (2*Real.pi-v)/2=Real.pi-v/2 by ring,Real.sin_pi_sub,Real.cos_pi_sub,mul_neg,neg_div]

noncomputable def gapsBound (R s : ℝ) := gap R s + 4*gap R (s/4)

theorem gapsBound_mono {R : ℝ} (hR : R∈Ico (0:ℝ) 1) :
    MonotoneOn (gapsBound R) (Icc 0 (8*Real.pi/5)) := by
  have H (s : ℝ) : HasDerivAt (gapsBound R) (gapD R s + gapD R (s/4)) s := by
    have h := (gap_deriv hR s).add (((gap_deriv hR (s/4)).comp s ((hasDerivAt_id s).div_const 4)).const_mul 4)
    convert! h using 1
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
  · exact fun s _ => (H s).continuousAt.continuousWithinAt
  · exact fun s _ => (H s).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' := interior_subset hs
    have T := gapD_antitone hR (show s/4∈Icc (0:ℝ) (2*Real.pi) from ⟨by linarith [hs'.1],by linarith [hs'.2, Real.pi_pos]⟩)
       (show 2*Real.pi-s∈Icc (0:ℝ) (2*Real.pi) from ⟨by linarith [hs'.2,Real.pi_pos],by linarith [hs'.1]⟩) (by linarith [hs'.2])
    rw [gapD_reflect] at T
    rw [(H s).deriv]
    linarith

theorem four_gaps {R a b c e : ℝ} (hR : R∈Ico (0:ℝ) 1)
    (ha : a∈Icc 0 (2*Real.pi)) (hb : b∈Icc 0 (2*Real.pi))
    (hc : c∈Icc 0 (2*Real.pi)) (he : e∈Icc 0 (2*Real.pi)) :
    gap R a + gap R b + gap R c + gap R e ≤ 4 * gap R ((a+b+c+e)/4) := by
  have H (x y : ℝ) (hx : x∈Icc 0 (2*Real.pi)) (hy : y∈Icc 0 (2*Real.pi)) :
      gap R x + gap R y ≤ 2*gap R ((x+y)/2) := by
    have Hc := (gap_concave hR).2
    have hh := Hc hx hy (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hh
    rw [show (1:ℝ)/2*x+1/2*y=(x+y)/2 by ring] at hh
    linarith
  have T := H ((a+b)/2) ((c+e)/2)
    ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
    ⟨by linarith [hc.1,he.1],by linarith [hc.2,he.2]⟩
  rw [show ((a+b)/2+(c+e)/2)/2=(a+b+c+e)/4 by ring] at T
  linarith [H a b ha hb,H c e hc he]

theorem finite_arc_envelope40 {R a b c₀ e : ℝ} (hR : R∈Ico (0:ℝ) 1)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c₀) (he : 0≤e)
    (hspan : a+b+c₀+e ≤ Real.pi+2*Real.arcsin (2/5)) :
    gap R a + gap R b + gap R c₀ + gap R e +
      gap R (2*Real.pi-(a+b+c₀+e)) ≤ 8*Real.arcsin (p*R) := by
  let L : ℝ := Real.pi+2*Real.arcsin (2/5)
  change _ ≤ L at hspan
  have hL₀ : 0 ≤ L := by
    have H := Real.arcsin_nonneg.2 (by norm_num : (0:ℝ)≤2/5)
    dsimp [L]; linarith [Real.pi_pos]
  have hL₁ : L≤8*Real.pi/5 := by
    have H := Real.arcsin_lt_arcsin (show (-1:ℝ)≤2/5 by norm_num) (show (2:ℝ)/5<p by linarith [p_bounds.1]) p_mem.2.le
    rw [arcsin_p] at H
    dsimp [L]; linarith [Real.pi_pos]
  have J := four_gaps hR
    (show a∈Icc 0 (2*Real.pi) from ⟨ha,by linarith [Real.pi_pos]⟩)
    (show b∈Icc 0 (2*Real.pi) from ⟨hb,by linarith [Real.pi_pos]⟩)
    (show c₀∈Icc 0 (2*Real.pi) from ⟨hc,by linarith [Real.pi_pos]⟩)
    (show e∈Icc 0 (2*Real.pi) from ⟨he,by linarith [Real.pi_pos]⟩)
  have M := gapsBound_mono hR (show a+b+c₀+e∈Icc 0 (8*Real.pi/5) from ⟨by linarith,hspan.trans hL₁⟩)
    (show L∈Icc 0 (8*Real.pi/5) from ⟨hL₀,hL₁⟩) hspan
  have C : gapsBound R L = 2*Real.arcsin (c (2/5)*R)+8*Real.arcsin (d*R) := by
    unfold gapsBound gap
    have HL : L/2=Real.arcsin (2/5)+Real.pi/2 := by dsimp [L]; ring
    have G : Real.sin ((L/4)/2)=d := by unfold d; congr 1; dsimp [L]; ring
    rw [HL, Real.sin_add_pi_div_two, Real.cos_arcsin,G]
    simp only [c, mul_comm R]
    ring
  rw [gap_reflect]
  change gap R (a+b+c₀+e)+4*gap R ((a+b+c₀+e)/4) ≤ gapsBound R L at M
  rw [C] at M
  linarith [one_site40 hR.1 hR.2.le]

#print axioms gapsBound_mono
#print axioms finite_arc_envelope40
end Alexander
