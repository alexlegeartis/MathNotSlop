import HNeg
import HPos
import Kernel
import ActualLimits
import ActualMono
open Set Filter Topology
namespace GuoQi
set_option backward.isDefEq.respectTransparency false

lemma actualH_d (dg : DigammaInput) {x : ℝ} (hx : -1<x) : HasDerivAt actualH (h1 x) x := by
  apply (dh gamma hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact actualH_eq dg hy

lemma actualH_d2 (dg : DigammaInput) {x : ℝ} (hx : -1<x) : HasDerivAt (deriv actualH) (h2 x) x := by
  apply (dh1 hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (actualH_d dg hy).deriv

lemma hConvex (I : IntegralInput) : ConvexOn ℝ (Ioi 0) H := by
  apply H_convex I
  intro z hz
  simpa only [one_div] using (QiKernel.conv hz).convexOn

lemma Scaled (I : IntegralInput) {p : ℕ} (hp : 1<p) : StrictAntiOn (fun t => t^(p-1)*S p t) (Ioi 0) := by
  exact scale_from_kernel I p hp (fun ha hab hz => QiKernel.inc hz ha (ha.trans hab) hab)

lemma NormalizedG (I : IntegralInput) {j : ℕ} (hj : 2≤j) : StrictAntiOn (G j) (Ioi 0) := by
  apply G_strictAnti hj
  simpa only [show j+2-1=j+1 by omega] using Scaled I (show 1<j+2 by omega)

/-- Guo–Qi (2009), Remark 3; journal (2010), Remark 1.9, with strict second derivative signs. -/
theorem remark19 (dg : DigammaInput) (I : IntegralInput) :
  StrictConcaveOn ℝ (Ioo (-1) 1) actualH ∧ StrictConvexOn ℝ (Ioi 1) actualH ∧
  (∀ x ∈ Ioo (-1:ℝ) 1, deriv (deriv actualH) x < 0) ∧
  (∀ x > 1, 0 < deriv (deriv actualH) x) ∧ deriv (deriv actualH) 1 = 0 ∧
  deriv (deriv actualH) 0 = -6 * R 4 0 := by
  have neg : ∀ x ∈ Ioo (-1:ℝ) 1, deriv (deriv actualH) x < 0 := fun x hx => by
    rw [(actualH_d2 dg hx.1).deriv]; exact h2_neg hx.1 hx.2
  have pos : ∀ x > 1, 0 < deriv (deriv actualH) x := fun x hx => by
    rw [(actualH_d2 dg (by linarith)).deriv]; exact h2_pos (H_mono I) (hConvex I) hx
  have cont : ContinuousOn actualH (Ioi (-1)) := fun x hx => (actualH_d dg hx).continuousAt.continuousWithinAt
  refine ⟨strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) (cont.mono Ioo_subset_Ioi_self) neg,
    strictConvexOn_of_deriv2_pos' (convex_Ioi _) (cont.mono (Ioi_subset_Ioi (by norm_num))) pos,
    neg,pos,?_,?_⟩
  · rw [(actualH_d2 dg (x:=1) (by norm_num)).deriv,h2_one]
  · rw [(actualH_d2 dg (x:=0) (by norm_num)).deriv]; simp [h2]; ring

/-- Guo–Qi (2009), Remark 4; journal (2010), Remark 1.11, with all endpoint limits. -/
theorem remark111 (dg : DigammaInput) (I : IntegralInput)
    (asy : ∀ p : ℕ, 1 < p → Tendsto (fun u:ℝ => u^(p-1)*S p u) atTop (𝓝 ((p-1:ℕ):ℝ)⁻¹)) :
    ∀ i : ℕ, 1 ≤ i → (Odd i → StrictAntiOn (actualG i) (Ioi (-1))) ∧
      (Even i → StrictMonoOn (actualG i) (Ioi (-1))) ∧
      Tendsto (actualG i) (𝓝[>] (-1)) (if Odd i then atTop else atBot) ∧
      Tendsto (actualG i) atTop (𝓝 (if i=1 then 1 else 0)) := by
  intro i hi
  have hm := NormalizedG I (j:=i+1) (by omega)
  exact ⟨fun ho _ hx _ _ hxy => (actualG_compare dg i hi hm hx hxy).1 ho,
    fun he _ hx _ _ hxy => (actualG_compare dg i hi hm hx hxy).2 he,
    actualG_left dg i hi,actualG_right dg i hi asy⟩

/-- The derivative vanishes only at the scale u=1, as in the pinned proof. -/
lemma G_derivative (I : IntegralInput) {j : ℕ} (hj : 2≤j) :
    (∀ u>0, u≠1 → deriv (G j) u < 0) ∧ deriv (G j) 1 = 0 := by
  have hm : StrictAntiOn (fun t => t^(j+1)*S (j+2) t) (Ioi 0) := by
    simpa only [show j+2-1=j+1 by omega] using Scaled I (show 1<j+2 by omega)
  constructor
  · intro u hu hne; rw [(dG hj hu).deriv]; exact normalized_comparison hj hm hu hne
  · rw [(dG hj (u:=1) (by norm_num)).deriv]; simp [G1]

#print axioms remark19
#print axioms remark111
#print axioms G_derivative
#print axioms actualH_d2
#print axioms actualG_eq
#print axioms h2_pos
#print axioms h2_neg
#print axioms G_zero
#print axioms G_atTop
#print axioms Scaled
#print axioms hConvex
#print axioms poly_series
end GuoQi
