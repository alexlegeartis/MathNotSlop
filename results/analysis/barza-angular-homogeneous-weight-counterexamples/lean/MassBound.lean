import Geometry
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

lemma mass_affine_ind {c k:ℝ} (hc:0≤c) (hk:0≤k) (D:Set Point) {S:Set Point}
    (hS:MeasurableSet S) :
    mass (fun z=>c+k*ind S z) D=ENNReal.ofReal c*volume D+ENNReal.ofReal k*volume (D∩S) := by
  have he:∀ z:Point,ENNReal.ofReal (c+k*ind S z)=ENNReal.ofReal c+S.indicator (fun _=>ENNReal.ofReal k) z := by
    intro z
    by_cases hz:z∈S
    · simp [ind_in hz,hz,ENNReal.ofReal_add hc hk]
    · simp [ind_out hz,hz]
  unfold mass
  simp_rw [he]
  rw [lintegral_add_left measurable_const,setLIntegral_const,setLIntegral_indicator hS,setLIntegral_const,inter_comm]

lemma uM_pointwise_bound {r M:ℝ} (hr:1≤r) (hM:0≤M) {D:Set Point} (hD:BoundedDomain D)
    {z:Point} (hz:z∈D) :
    uM r M z ≤ ((volume D).toReal)^(r-1) +
      (M^r * (160*(volume (D∩Band 2 4)).toReal)^(r-1))*ind (Band 1 2) z := by
  have hx:0<z.1:=(hD.2.1 hz).1
  have hy:0<z.2:=(hD.2.1 hz).2
  have hxy:=mul_nonneg hx.le hy.le
  have hb:=Real.rpow_le_rpow hxy (xy_le_area hD hz) (sub_nonneg.mpr hr)
  unfold uM
  rw [max_eq_right hxy]
  by_cases h1:z∈Band 1 2
  · rw [ind_in h1]
    have hb2:=Real.rpow_le_rpow hxy (xy_le_band_area hD ⟨hz,h1⟩) (sub_nonneg.mpr hr)
    have hm:=Real.rpow_nonneg hM r
    simp only [mul_one,mul_add]
    have hh:=mul_le_mul_of_nonneg_right hb2 hm
    linarith
  · rw [ind_out h1,mul_zero,add_zero,mul_zero,add_zero,mul_one]
    exact hb

lemma rpow_prod_one {x r:ℝ} (hx:0≤x) (hr:1≤r) : x^(r-1)*x=x^r := by
  calc
    _ = x^(r-1)*x^(1:ℝ) := by rw [Real.rpow_one]
    _ = x^(r-1+1) := (Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hr) zero_le_one).symm
    _ = _ := by rw [show r-1+1=r by ring]
lemma add_rpow_lower {x y r:ℝ} (hx:0≤x) (hy:0≤y) (hr:1≤r) : x^r+y^r≤(x+y)^r := by
  have h1:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx (le_add_of_nonneg_right hy) (sub_nonneg.mpr hr)) hx
  have h2:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy (le_add_of_nonneg_left hx) (sub_nonneg.mpr hr)) hy
  rw [rpow_prod_one hx hr] at h1
  rw [rpow_prod_one hy hr] at h2
  calc
    _ ≤ (x+y)^(r-1)*x+(x+y)^(r-1)*y := add_le_add h1 h2
    _ = _ := by rw [←mul_add,rpow_prod_one (add_nonneg hx hy) hr]

def K (r:ℝ) : ℝ := 2*160^(r-1)
lemma K_ge_one {r:ℝ} (hr:1≤r) : 1≤K r := by
  unfold K
  linarith [Real.one_le_rpow (by norm_num : (1:ℝ)≤160) (sub_nonneg.mpr hr)]

lemma mass_vM {M:ℝ} (hM:0≤M) (D:Set Point) :
    mass (vM M) D=volume D+ENNReal.ofReal M*volume (D∩Band 2 4) := by
  unfold vM
  rw [mass_affine_ind zero_le_one hM D (measurable_Band 2 4),ENNReal.ofReal_one,one_mul]

/-- The actual weighted measure estimates on every bounded nonnull measurable
downset in the quadrant, uniformly in the bump height. -/
theorem massBound {r M:ℝ} (hr:1≤r) (hM:0≤M) {D:Set Point} (hD:BoundedDomain D) :
    mass (uM r M) D≠∞ ∧ mass (vM M) D≠∞ ∧ 0<(mass (vM M) D).toReal ∧
      (mass (uM r M) D).toReal≤K r*((mass (vM M) D).toReal)^r := by
  let d:ℝ:=(volume D).toReal
  let b:ℝ:=(volume (D∩Band 2 4)).toReal
  let c:ℝ:=d^(r-1)
  let k:ℝ:=M^r*(160*b)^(r-1)
  have hd0:0≤d:=ENNReal.toReal_nonneg
  have hb0:0≤b:=ENNReal.toReal_nonneg
  have hd:0<d:=ENNReal.toReal_pos hD.2.2.2.2 (domain_volume_finite hD)
  have hc:0≤c:=Real.rpow_nonneg hd0 _
  have hk:0≤k:=mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg (by positivity) _)
  have hle: mass (uM r M) D≤mass (fun z=>c+k*ind (Band 1 2) z) D :=
    setLIntegral_mono' hD.1 (fun z hz=>ENNReal.ofReal_le_ofReal (uM_pointwise_bound hr hM hD hz))
  rw [mass_affine_ind hc hk D (measurable_Band 1 2)] at hle
  have e1:ENNReal.ofReal c*volume D≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (domain_volume_finite hD)
  have e2:ENNReal.ofReal k*volume (D∩Band 1 2)≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (band_volume_finite hD 1 2)
  have e12:ENNReal.ofReal c*volume D+ENNReal.ofReal k*volume (D∩Band 1 2)≠∞:=ENNReal.add_ne_top.mpr ⟨e1,e2⟩
  have hu:mass (uM r M) D≠∞:=ne_top_of_le_ne_top e12 hle
  have hreal:=ENNReal.toReal_mono e12 hle
  rw [ENNReal.toReal_add e1 e2,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal hk] at hreal
  change (mass (uM r M) D).toReal≤c*d+k*(volume (D∩Band 1 2)).toReal at hreal
  have harea:=band_area_bound hD.1 hD.2.1 hD.2.2.1
  have hbfin:2*volume (D∩Band 2 4)≠∞:=ENNReal.mul_ne_top (by norm_num) (band_volume_finite hD 2 4)
  have harea':(volume (D∩Band 1 2)).toReal≤2*b:=by
    have H:=ENNReal.toReal_mono hbfin harea
    rw [ENNReal.toReal_mul] at H
    simpa [b] using H
  have vv:mass (vM M) D=volume D+ENNReal.ofReal M*volume (D∩Band 2 4):=mass_vM hM D
  have ev:ENNReal.ofReal M*volume (D∩Band 2 4)≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (band_volume_finite hD 2 4)
  have hv:mass (vM M) D≠∞:=by rw [vv]; exact ENNReal.add_ne_top.mpr ⟨domain_volume_finite hD,ev⟩
  have vval:(mass (vM M) D).toReal=d+M*b:=by
    rw [vv,ENNReal.toReal_add (domain_volume_finite hD) ev,ENNReal.toReal_mul,ENNReal.toReal_ofReal hM]
  refine ⟨hu,hv,by rw [vval]; positivity,?_⟩
  have hmul:=mul_le_mul_of_nonneg_left harea' hk
  have hfirst:(mass (uM r M) D).toReal≤c*d+k*(2*b):=hreal.trans (add_le_add le_rfl hmul)
  have hcEq:c*d=d^r:=rpow_prod_one hd0 hr
  have hkEq:k*(2*b)=K r*(M*b)^r:=by
    unfold k K
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤160) hb0,Real.mul_rpow hM hb0,←rpow_prod_one hb0 hr]
    ring
  rw [hcEq,hkEq] at hfirst
  rw [vval]
  calc
    _ ≤ d^r+K r*(M*b)^r := hfirst
    _ ≤ K r*d^r+K r*(M*b)^r := add_le_add (by
      have H:=mul_le_mul_of_nonneg_right (K_ge_one hr) (Real.rpow_nonneg hd0 r)
      simpa using H) le_rfl
    _ ≤ _ := by
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (add_rpow_lower hd0 (mul_nonneg hM hb0) hr) ((K_ge_one hr).trans' zero_le_one)

end
end Barza
