import SortLaw
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section

lemma cdf_surj (P : Measure ℝ) (hc : Continuous (cdf P)) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    ∃ x, cdf P x = u := by
  obtain ⟨a,ha⟩ := (tendsto_cdf_atBot P).eventually (gt_mem_nhds hu.1) |>.exists
  obtain ⟨b,hb⟩ := (tendsto_cdf_atTop P).eventually (lt_mem_nhds hu.2) |>.exists
  have hab : a ≤ b := by
    by_contra! h
    linarith [monotone_cdf P h.le]
  rcases intermediate_value_Icc hab hc.continuousOn ⟨ha.le,hb.le⟩ with ⟨x,_,hx⟩
  exact ⟨x,hx⟩
def qfun (P : Measure ℝ) (hc : Continuous (cdf P)) (u : ℝ) : ℝ :=
  if hu : u ∈ Ioo (0:ℝ) 1 then Classical.choose (cdf_surj P hc hu) else 0
lemma qinv (P : Measure ℝ) (hc : Continuous (cdf P)) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    cdf P (qfun P hc u)=u := by
  rw [qfun,dif_pos hu]
  exact Classical.choose_spec (cdf_surj P hc hu)
lemma qstrict (P : Measure ℝ) (hc : Continuous (cdf P)) : StrictMonoOn (qfun P hc) (Ioo 0 1) := by
  intro a ha b hb hab
  by_contra! h
  have H := monotone_cdf P h
  rw [qinv P hc ha,qinv P hc hb] at H
  linarith
lemma qmeas (P : Measure ℝ) (hc : Continuous (cdf P)) : Measurable (qfun P hc) := by
  apply measurable_of_restrict_of_restrict_compl (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)
  · exact (show Monotone (fun u : Ioo (0:ℝ) 1 => qfun P hc u) by intro a b hab; exact (qstrict P hc).monotoneOn a.property b.property hab).measurable
  · have H : (fun u : ↥((Ioo (0:ℝ) 1)ᶜ) => qfun P hc u) = fun _ => 0 := by
      funext u; rw [qfun,dif_neg u.property]
    change Measurable (fun u : ↥((Ioo (0:ℝ) 1)ᶜ) => qfun P hc u); rw [H]; exact measurable_const

lemma U_Iio {r : ℝ} (hr : r∈Icc (0:ℝ) 1) : U (Iio r)=ENNReal.ofReal r := by
  rw [U,Measure.restrict_apply measurableSet_Iio]
  have h : Iio r ∩ Ioo (0:ℝ) 1 = Ioo 0 r := by
    ext x
    exact ⟨fun H => ⟨H.2.1,H.1⟩, fun H => ⟨H.2,H.1,lt_of_lt_of_le H.2 hr.2⟩⟩
  rw [h, Real.volume_Ioo, sub_zero]
lemma U_Iic {r : ℝ} (hr : r∈Icc (0:ℝ) 1) : U (Iic r)=ENNReal.ofReal r := by
  have h : U {r} = 0 := by
    unfold U
    exact le_antisymm ((Measure.restrict_le_self) _ |>.trans (by simp)) bot_le
  have e : Iic r = Iio r ∪ {r} := by ext x; simp
  have hd : Disjoint (Iio r) ({r} : Set ℝ) := Set.disjoint_left.mpr fun x hx hy => by rw [mem_singleton_iff.mp hy] at hx; exact (lt_irrefl r) (Set.mem_Iio.mp hx)
  rw [e, measure_union hd (measurableSet_singleton r),h,add_zero,U_Iio hr]

lemma inverse_law (P : Measure ℝ) [IsProbabilityMeasure P] {q : ℝ→ℝ}
    (hm : Measurable q) (hinv : ∀ u ∈ Ioo (0:ℝ) 1, cdf P (q u)=u) :
    U.map q = P := by
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hm measurableSet_Iic, ← ofReal_cdf]
  have ha : cdf P a ∈ Icc (0:ℝ) 1 := ⟨cdf_nonneg P a,cdf_le_one P a⟩
  have Hlo : ∀ᵐ u ∂U, u ∈ Iio (cdf P a) → q u ∈ Iic a := by
    filter_upwards [U_ae] with u hu hx
    change q u ≤ a
    by_contra! h
    have H := monotone_cdf P h.le
    rw [hinv u hu] at H
    exact (not_le_of_gt hx) H
  have Hhi : ∀ᵐ u ∂U, q u ∈ Iic a → u ∈ Iic (cdf P a) := by
    filter_upwards [U_ae] with u hu hx
    have H := monotone_cdf P hx
    rwa [hinv u hu] at H
  exact le_antisymm (by simpa [U_Iic ha] using (measure_mono_ae Hhi : U (q ⁻¹' Iic a) ≤ U (Iic (cdf P a))))
    (by simpa [U_Iio ha] using (measure_mono_ae Hlo : U (Iio (cdf P a)) ≤ U (q ⁻¹' Iic a)))
lemma qlaw (P : Measure ℝ) [IsProbabilityMeasure P] (hc : Continuous (cdf P)) :
    U.map (qfun P hc)=P := inverse_law _ (qmeas P hc) (fun u hu => qinv P hc hu)
end
end SP
