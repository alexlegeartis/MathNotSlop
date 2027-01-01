import Embedding
import Height
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace Barza
noncomputable section

/-- The original R_+² includes the axes; they are Lebesgue null. -/
def closedQ : Set Point := Ici (0:ℝ) ×ˢ Ici (0:ℝ)
lemma Weight.integrable_closed_square {w:Point→ℝ} (hw:Weight w) {R:ℝ} (hR:0<R) :
    IntegrableOn w (Icc 0 R ×ˢ Icc 0 R) := by
  have he: Ioo (0:ℝ) R ×ˢ Ioo 0 R =ᵐ[(volume:Measure ℝ).prod volume] Icc 0 R ×ˢ Icc 0 R :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  exact (integrableOn_congr_set_ae he).mp (hw.integrable_square hR)

lemma Weight.locally_integrable {w:Point→ℝ} (hw:Weight w) : LocallyIntegrableOn w closedQ := by
  intro x hx
  let R:=max x.1 x.2+1
  have hxp:0≤x.1:=hx.1
  have hR:0<R := by dsimp [R]; linarith [le_max_left x.1 x.2]
  refine ⟨Icc 0 R ×ˢ Icc 0 R,?_,hw.integrable_closed_square hR⟩
  apply mem_nhdsWithin.mpr
  refine ⟨Iio R ×ˢ Iio R,isOpen_Iio.prod isOpen_Iio,?_,?_⟩
  · exact ⟨by change x.1<R; dsimp [R]; linarith [le_max_left x.1 x.2],by change x.2<R; dsimp [R]; linarith [le_max_right x.1 x.2]⟩
  · intro y hy
    exact ⟨⟨hy.2.1,hy.1.1.le⟩,⟨hy.2.2,hy.1.2.le⟩⟩

lemma weight_of_local {w:Point→ℝ} (hw:Measurable w) (hp:∀ z∈Q,0<w z) (hl:LocallyIntegrableOn w closedQ) : Weight w := by
  refine ⟨hw,hp,?_⟩
  intro R hR
  have hc:IntegrableOn w (Icc 0 R ×ˢ Icc 0 R) := hl.integrableOn_compact_subset
    (fun z hz=>⟨hz.1.1,hz.2.1⟩) (isCompact_Icc.prod isCompact_Icc)
  have he: Ioo (0:ℝ) R ×ˢ Ioo 0 R =ᵐ[(volume:Measure ℝ).prod volume] Icc 0 R ×ˢ Icc 0 R :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hi:IntegrableOn w (rectangle R R):=(integrableOn_congr_set_ae he).mpr hc
  have hnon:0≤ᵐ[volume.restrict (rectangle R R)] w := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (rectangle R R) from measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    exact (hp z ⟨hz.1.1,hz.2.1⟩).le
  exact (hasFiniteIntegral_iff_ofReal hnon).mp hi.2 |>.ne

lemma uM_angular_data {p q M t:ℝ} (hp:0<p) (hpq:p≤q) (hM:0≤M) (ht:0<t) :
    lineMass (fun y=>uM (q/p) M (1,y)) (Ioo 0 t)≠∞ ∧
    lineMass (fun y=>vM M (1,y)) (Ioo 0 t)≠∞ ∧
    0<slicePrimitive (vM M) t ∧ tailMass (slicePrimitive (vM M)) t≠∞ ∧ 0<tail (slicePrimitive (vM M)) t := by
  have hr:1≤q/p:=(le_div_iff₀ hp).mpr (by simpa using hpq)
  rw [lineMass_congr measurableSet_Ioo (fun y hy=>uM_slice hy.1),
    lineMass_congr measurableSet_Ioo (fun y hy=>vM_slice hy.1),vM_slicePrimitive]
  exact ⟨(uAng_upper hr hM ht).1,(vAng_primitive hM ht).1,VM_pos hM ht,(JM_bounds hM ht).1,JM_pos hM ht⟩

lemma stair_angular_data {t:ℝ} (ht:0<t) :
    lineMass (fun y=>uPhi stair (1,y)) (Ioo 0 t)≠∞ ∧
    lineMass (fun y=>vPhi stair (1,y)) (Ioo 0 t)≠∞ ∧
    0<slicePrimitive (vPhi stair) t ∧ tailMass (slicePrimitive (vPhi stair)) t≠∞ ∧ 0<tail (slicePrimitive (vPhi stair)) t := by
  rw [lineMass_congr measurableSet_Ioo (fun y hy=>uStair_slice hy.1),
    lineMass_congr measurableSet_Ioo (fun y hy=>vStair_slice hy.1), vStair_slicePrimitive]
  exact ⟨primE_fin _,primV_fin _,ht.trans_le (primV_lower ht),(JS_bounds ht).1,JS_pos ht⟩

/-- Full stated nonnovel rectangle comparison with local integrability on the
closed quadrant, α,β>-2 and the literal scaling equation. -/
theorem source_rectangle_comparison (prior:SinnamonPrior) {u v:Point→ℝ}
    (hu:Measurable u) (hv:Measurable v) (hup:∀ z∈Q,0<u z) (hvp:∀ z∈Q,0<v z)
    (hui:LocallyIntegrableOn u closedQ) (hvi:LocallyIntegrableOn v closedQ)
    {α β p q:ℝ} (ha:-2<α) (hb:-2<β) (hp:0<p) (hpq:p≤q)
    (scale:(α+2)/q=(β+2)/p) (huh:Homogeneous u α) (hvh:Homogeneous v β) :
    A2 u v p q≤C2 u v p q ∧ C2 u v p q≤(2:ℝ≥0∞)^(1/p)*A2 u v p q ∧
    heightCriterion u v (α+2) (β+2) p q=A2 u v p q := by
  have Hα:0<α+2:=by linarith
  have Hβ:0<β+2:=by linarith
  have hq:=hp.trans_le hpq
  have Hscale:(α+2)/(β+2)=q/p:=by
    apply (div_eq_div_iff Hβ.ne' hp.ne').mpr
    have H: (α+2)*p=(β+2)*q:=(div_eq_div_iff hq.ne' hp.ne').mp scale
    nlinarith
  have Huh:Homogeneous u (α+2-2):=by simpa using huh
  have Hvh:Homogeneous v (β+2-2):=by simpa using hvh
  have Hu:=weight_of_local hu hup hui
  have Hv:=weight_of_local hv hvp hvi
  exact ⟨(rectangle_comparison prior Hu Hv Hα Hβ hp hpq Hscale Huh Hvh).1,
    (rectangle_comparison prior Hu Hv Hα Hβ hp hpq Hscale Huh Hvh).2,
    height_eq_rect Hu Hv Hα Hβ hp hq Hscale Huh Hvh⟩

end
end Barza
