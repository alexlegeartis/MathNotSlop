import Staircase
import Scalar
import Criteria
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

lemma prod_power_finite {a b R:ℝ} (ha:-1<a) (hb:-1<b) (hR:0<R) :
    (∫⁻ z in rectangle R R, ENNReal.ofReal (z.1^a)*ENNReal.ofReal (z.2^b))≠∞ := by
  have hia:= (intervalIntegral.integrableOn_Ioo_rpow_iff (s:=a) hR).mpr ha
  have hib:= (intervalIntegral.integrableOn_Ioo_rpow_iff (s:=b) hR).mpr hb
  have hfa:AEMeasurable (fun x:ℝ=>ENNReal.ofReal (x^a)) (volume.restrict (Ioo 0 R)):=hia.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfb:AEMeasurable (fun x:ℝ=>ENNReal.ofReal (x^b)) (volume.restrict (Ioo 0 R)):=hib.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  change (∫⁻ z, ENNReal.ofReal (z.1^a)*ENNReal.ofReal (z.2^b) ∂((volume:Measure ℝ).prod volume).restrict (Ioo 0 R ×ˢ Ioo 0 R))≠∞
  rw [←Measure.prod_restrict,lintegral_prod_mul hfa hfb]
  apply ENNReal.mul_ne_top
  · rw [←ofReal_integral_eq_lintegral_ofReal hia ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx=>Real.rpow_nonneg hx.1.le a))]
    exact ENNReal.ofReal_ne_top
  · rw [←ofReal_integral_eq_lintegral_ofReal hib ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx=>Real.rpow_nonneg hx.1.le b))]
    exact ENNReal.ofReal_ne_top

lemma sqrt_ratio {x y:ℝ} (hx:0<x) (hy:0≤y) : Real.sqrt (y/x)=x^(-1/2:ℝ)*y^(1/2:ℝ) := by
  rw [Real.sqrt_div hy,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hx.le]
  ring

lemma helper_square_finite {R:ℝ} (hR:0<R) :
    mass (fun z=>1+z.1^(-1/2:ℝ)*z.2^(1/2:ℝ)) (rectangle R R)≠∞ := by
  unfold mass
  have he:∀ z∈rectangle R R, ENNReal.ofReal (1+z.1^(-1/2:ℝ)*z.2^(1/2:ℝ))=
      1+ENNReal.ofReal (z.1^(-1/2:ℝ))*ENNReal.ofReal (z.2^(1/2:ℝ)) := by
    intro z hz
    have hx:0<z.1:=hz.1.1
    have hy:0<z.2:=hz.2.1
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),ENNReal.ofReal_one]
  change (∫⁻ z in rectangle R R, ENNReal.ofReal (1+z.1^(-1/2:ℝ)*z.2^(1/2:ℝ)))≠∞
  have heae : (fun z:Point=>ENNReal.ofReal (1+z.1^(-1/2:ℝ)*z.2^(1/2:ℝ))) =ᵐ[volume.restrict (rectangle R R)]
      (fun z:Point=>1+ENNReal.ofReal (z.1^(-1/2:ℝ))*ENNReal.ofReal (z.2^(1/2:ℝ))) :=
    (ae_restrict_iff' (show MeasurableSet (rectangle R R) from measurableSet_Ioo.prod measurableSet_Ioo)).mpr (Filter.Eventually.of_forall he)
  rw [lintegral_congr_ae heae,lintegral_add_left measurable_const,setLIntegral_const,one_mul]
  exact ENNReal.add_ne_top.mpr ⟨domain_volume_finite (rectangle_domain hR hR),prod_power_finite (by norm_num) (by norm_num) hR⟩

lemma uStair_squareFinite : SquareFinite (uPhi stair) := by
  intro R hR
  apply ne_top_of_le_ne_top (helper_square_finite hR)
  exact setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) (fun z hz=>ENNReal.ofReal_le_ofReal (by
    have hx:0<z.1:=hz.1.1
    have hy:0<z.2:=hz.2.1
    have hQ:z∈Q:=⟨hx,hy⟩
    unfold uPhi
    rw [if_pos hQ]
    change stair (z.2/z.1)≤1+z.1^(-1/2:ℝ)*z.2^(1/2:ℝ)
    rw [←sqrt_ratio hx hy.le]
    exact stair_upper _))
lemma vStair_squareFinite : SquareFinite (vPhi stair) := by
  intro R hR
  apply ne_top_of_le_ne_top (helper_square_finite hR)
  exact setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) (fun z hz=>ENNReal.ofReal_le_ofReal (by
    have hx:0<z.1:=hz.1.1
    have hy:0<z.2:=hz.2.1
    have hQ:(2*z.1,z.2)∈Q:=⟨mul_pos (by norm_num) hx,hy⟩
    unfold vPhi uPhi
    rw [if_pos hQ]
    change stair (z.2/(2*z.1))≤1+z.1^(-1/2:ℝ)*z.2^(1/2:ℝ)
    rw [←sqrt_ratio hx hy.le]
    apply (stair_upper _).trans
    apply add_le_add_right
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left hy.le hx
    linarith))

def US : ℝ→ℝ := fun t=>(primE t).toReal
def VS : ℝ→ℝ := fun t=>(primV t).toReal
def JS : ℝ→ℝ := tail VS

lemma VS_upper {s:ℝ} (hs:0<s) : VS s≤s*(1+Real.sqrt s) := by
  have H:=primitive_upper (f:=fun y=>stair (y/2)) hs.le (by positivity : 0≤1+Real.sqrt s)
    (fun y hy=>(stair_upper (y/2)).trans (add_le_add le_rfl (Real.sqrt_le_sqrt (by linarith [hy.2,hy.1]))))
  exact H.2.trans_eq (mul_comm _ _)

lemma JS_bounds {t:ℝ} (ht:0<t) : tailMass VS t≠∞ ∧ 1/t≤JS t := by
  have Hlo: lineMass (fun s=>s^(-2:ℝ)) (Ioi t)≤tailMass VS t:=by
    apply lineMass_mono measurableSet_Ioi
    intro s hs
    have hpos:0<s:=ht.trans hs
    rw [←s_mul_negThree hpos]
    exact mul_le_mul_of_nonneg_right (primV_lower hpos) (Real.rpow_nonneg hpos.le _)
  have Hhi: tailMass VS t≤lineMass (fun s=>s^(-2:ℝ)+s^(-3/2:ℝ)) (Ioi t):=by
    apply lineMass_mono measurableSet_Ioi
    intro s hs
    have hpos:0<s:=ht.trans hs
    calc
      _ ≤ (s*(1+Real.sqrt s))*s^(-3:ℝ):=mul_le_mul_of_nonneg_right (VS_upper hpos) (Real.rpow_nonneg hpos.le _)
      _ = (s*s^(-3:ℝ))*(1+Real.sqrt s) := by ring
      _ = _ := by
        rw [s_mul_negThree hpos,mul_add,mul_one,Real.sqrt_eq_rpow,←Real.rpow_add hpos,show (-2:ℝ)+1/2= -3/2 by ring]
  have he:lineMass (fun s=>s^(-2:ℝ)+s^(-3/2:ℝ)) (Ioi t)=lineMass (fun s=>s^(-2:ℝ)) (Ioi t)+lineMass (fun s=>s^(-3/2:ℝ)) (Ioi t) := by
    unfold lineMass
    have h:=ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioi (a:=t))
    have he: (fun s:ℝ=>ENNReal.ofReal (s^(-2:ℝ)+s^(-3/2:ℝ))) =ᵐ[volume.restrict (Ioi t)]
      (fun s:ℝ=>ENNReal.ofReal (s^(-2:ℝ))+ENNReal.ofReal (s^(-3/2:ℝ))) := by
      filter_upwards [h] with s hs
      exact ENNReal.ofReal_add (Real.rpow_nonneg (ht.trans hs).le _) (Real.rpow_nonneg (ht.trans hs).le _)
    rw [lintegral_congr_ae he,lintegral_add_left' (integrableOn_Ioi_rpow_of_lt (by norm_num :(-2:ℝ)< -1) ht).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  rw [he,lineMass_negTwo ht,lineMass_rpow_tail (by norm_num : (-3/2:ℝ)< -1) ht] at Hhi
  have hf:tailMass VS t≠∞:=ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) Hhi
  refine ⟨hf,?_⟩
  rw [lineMass_negTwo ht] at Hlo
  have H:=ENNReal.toReal_mono hf Hlo
  rw [ENNReal.toReal_ofReal (one_div_nonneg.mpr ht.le)] at H
  exact H

lemma JS_pos {t:ℝ} (ht:0<t) : 0<JS t:=(one_div_pos.mpr ht).trans_le (JS_bounds ht).2

lemma uStair_slice {y:ℝ} (hy:0<y) : uPhi stair (1,y)=stair y := by
  classical
  unfold uPhi
  rw [if_pos (show (1,y)∈Q from ⟨by change 0<(1:ℝ); norm_num,hy⟩),div_one]
lemma vStair_slice {y:ℝ} (hy:0<y) : vPhi stair (1,y)=stair (y/2) := by
  classical
  unfold vPhi uPhi
  rw [if_pos (show (2*(1:ℝ),y)∈Q from ⟨by norm_num,hy⟩),mul_one]

theorem stair_angular_top : angular US VS JS 1 1=∞ := by
  by_contra ht
  let C:ℝ:=(angular US VS JS 1 1).toReal
  obtain ⟨t,htpos,h⟩:=angular_ratio_unbounded C
  have hC:0≤C:=ENNReal.toReal_nonneg
  have he:angularTerm US VS JS 1 1 t=US t/VS t:=by simp [angularTerm]
  have hA:=le_iSup (fun t:{t:ℝ//0<t}=>ENNReal.ofReal (angularTerm US VS JS 1 1 t.val)) ⟨t,htpos⟩
  change ENNReal.ofReal (angularTerm US VS JS 1 1 t)≤angular US VS JS 1 1 at hA
  rw [he] at hA
  change C<US t/VS t at h
  have h' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC).mpr h
  have e:ENNReal.ofReal C=angular US VS JS 1 1:=ENNReal.ofReal_toReal ht
  rw [e] at h'
  exact (not_lt_of_ge hA) h'

theorem stair_C2_bound : C2 (uPhi stair) (vPhi stair) 1 1≤2 :=
  C2_phi_bound stair_meas stair_one (fun D=>mass_finite_of_square vStair_squareFinite D.property)

end
end Barza
