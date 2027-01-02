import Counter2
import CDF
import Support
import Chord
import Mathlib.MeasureTheory.Measure.OpenPos
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {z : Ω→ℝ} {μ : Measure Ω}
lemma mom_neg (k : ℕ) (t : ℝ) :
    mom (fun u=>-z u) μ k t = (-1:ℝ)^k * mom z μ k (-t) := by
  unfold mom
  rw [←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u=>?_
  change (-z u)^k * Real.exp (t*(-z u)) = (-1:ℝ)^k * (z u^k * Real.exp ((-t)*z u))
  rw [neg_pow (z u) k,mul_neg,neg_mul]
  ring
lemma rat_neg (k : ℕ) (t : ℝ) :
    rat (fun u=>-z u) μ k t = (-1:ℝ)^k * rat z μ k (-t) := by
  unfold rat
  rw [mom_neg (z:=z) k t,mom_neg (z:=z) 0 t,pow_zero,one_mul]
  ring
lemma skew_neg (t:ℝ) : skew (fun u=>-z u) μ t = -skew z μ (-t) := by
  unfold skew
  rw [rat_neg (z:=z) 1 t,rat_neg (z:=z) 2 t,rat_neg (z:=z) 3 t]
  ring
lemma interval_full {x y : ℝ} {z : ℝ→ℝ} (hc : Continuous z) (hxy : x<y) :
    Full z (intervalLaw x y) := by
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMaxOn (show (Icc x y).Nonempty from ⟨x,le_rfl,hxy.le⟩) hc.abs.continuousOn
  apply bounded_full (B:=|z u|) hc.measurable
  unfold intervalLaw
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun t ht=>hu' (show t∈Icc x y from ⟨ht.1.le,ht.2⟩)
lemma convex_skew (kh : KhintchineInput) {x y : ℝ} {z : ℝ→ℝ}
    (hc : Continuous z) (hxy : x<y) (hv : ConvexOn ℝ (Icc x y) z) (t : ℝ) (ht : 0≤t) :
    0 ≤ skew z (intervalLaw x y) (-t) := by
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMinOn (show (Icc x y).Nonempty from ⟨x,le_rfl,hxy.le⟩) hc.continuousOn
  obtain ⟨v,hv1,hv'⟩ := isCompact_Icc.exists_isMaxOn (show (Icc x y).Nonempty from ⟨x,le_rfl,hxy.le⟩) hc.continuousOn
  let Y := fun r => -z u+z r
  let M := z v-z u
  have hcY : Continuous Y := hc.const_add _
  have hvY : ConvexOn ℝ (Icc x y) Y := by
    rw [show Y = z + (fun _=>-z u) from funext fun r=>add_comm _ _]
    exact hv.add_const (-z u)
  have hz : ∃ r∈Icc x y, Y r=0 := ⟨u,hu,by simp [Y]⟩
  have hcdf : ConcaveOn ℝ (Ici 0) (cdf Y (intervalLaw x y)) :=
    QiScalar.length_concave hcY hvY hz
  have hbd : ∀ᵐ r∂intervalLaw x y, Y r∈Icc 0 M := by
    unfold intervalLaw; rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun r hr=>?_
    have h : r∈Icc x y := ⟨hr.1.le,hr.2⟩
    have h1 : z u≤z r := hu' h
    have h2 : z r≤z v := hv' h
    exact ⟨by dsimp [Y]; linarith,by dsimp [Y,M]; linarith⟩
  have hM : 0≤M := sub_nonneg.mpr (show z u≤z v from hu' hv1)
  have H := unimodal_skew kh (interval_full hcY hxy) (interval_law_ne hxy)
    hcY.measurable hM hbd hcdf t ht
  change 0 ≤ skew (fun r => -z u+z r) (intervalLaw x y) (-t) at H
  rwa [shift_skew (-z u) (interval_full hc hxy) (interval_full hcY hxy) (interval_law_ne hxy)] at H
lemma concave_pos (kh : KhintchineInput) {x y : ℝ} {z : ℝ→ℝ}
    (hc : Continuous z) (hxy : x<y) (hv : ConcaveOn ℝ (Icc x y) z) : JointPos z (intervalLaw x y) := by
  apply joint_pos (interval_full hc hxy) (interval_law_ne hxy)
  intro t ht
  have H := convex_skew kh hc.neg hxy hv.neg t ht.le
  change 0 ≤ skew (fun u=>-z u) (intervalLaw x y) (-t) at H
  rw [skew_neg,neg_neg] at H
  linarith
lemma convex_neg (kh : KhintchineInput) {x y : ℝ} {z : ℝ→ℝ}
    (hc : Continuous z) (hxy : x<y) (hv : ConvexOn ℝ (Icc x y) z) : JointNeg z (intervalLaw x y) := by
  apply joint_neg (interval_full hc hxy) (interval_law_ne hxy)
  intro t ht
  simpa only [neg_neg] using convex_skew kh hc hxy hv (-t) (neg_nonneg.mpr ht.le)
lemma ae_le_interval {x y : ℝ} {Y : ℝ→ℝ} {d : ℝ} (hxy:x<y) (hc:Continuous Y)
    (h : ∀ᵐ r ∂intervalLaw x y, Y r≤d) : ∀ r∈Icc x y, Y r≤d := by
  have E : (fun r=>max (Y r) d) =ᵐ[intervalLaw x y] (fun _=>d) :=
    h.mono fun r hr=>max_eq_right hr
  unfold intervalLaw at E
  rw [restrict_Ioc_eq_restrict_Icc] at E
  have H := Measure.eqOn_Icc_of_ae_eq (μ:=volume) hxy.ne E (hc.max continuous_const).continuousOn continuousOn_const
  intro r hr
  exact max_eq_right_iff.mp (H hr)
lemma strict_convex_skew (kh : KhintchineInput) {x y : ℝ} {z : ℝ→ℝ}
    (hc : Continuous z) (hxy : x<y) (hs : StrictConvexOn ℝ (Icc x y) z)
    (hm : MonotoneOn z (Icc x y) ∨ AntitoneOn z (Icc x y)) :
    0 < skew z (intervalLaw x y) 0 := by
  have hv := hs.convexOn
  have H := convex_skew kh hc hxy hv 0 le_rfl
  rw [neg_zero] at H
  by_contra! h
  have hz0 := le_antisymm h H
  let c := min (z x) (z y)
  let Y := fun r => -c+z r
  let M := max (z x) (z y)-c
  have hx : x∈Icc x y := ⟨le_rfl,hxy.le⟩
  have hy : y∈Icc x y := ⟨hxy.le,le_rfl⟩
  have hM : 0≤M := sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))
  have hcY : Continuous Y := hc.const_add _
  have hvY : StrictConvexOn ℝ (Icc x y) Y := by
    rw [show Y = z + (fun _=>-c) from funext fun r=>add_comm _ _]
    exact hs.add_const (-c)
  have lo (r : ℝ) (hr : r∈Icc x y) : r∈Icc x y ∧ Y r∈Icc 0 M := by
    refine ⟨hr,?_⟩
    rcases hm with hm|hm
    · have h1 := hm hx hr hr.1
      have h2 := hm hr hy hr.2
      exact ⟨by dsimp [Y,c]; linarith [min_le_left (z x) (z y)],
        by dsimp [Y,M]; linarith [le_max_right (z x) (z y)]⟩
    · have h1 := hm hr hy hr.2
      have h2 := hm hx hr hr.1
      exact ⟨by dsimp [Y,c]; linarith [min_le_right (z x) (z y)],
        by dsimp [Y,M]; linarith [le_max_left (z x) (z y)]⟩
  have nz : Y x=0 ∨ Y y=0 := by
    rcases le_total (z x) (z y) with h|h
    · left; simp [Y,c,min_eq_left h]
    · right; simp [Y,c,min_eq_right h]
  have hzero : ∃ r∈Icc x y, Y r=0 := nz.elim (fun h=>⟨x,hx,h⟩) (fun h=>⟨y,hy,h⟩)
  have hcdf : ConcaveOn ℝ (Ici 0) (cdf Y (intervalLaw x y)) :=
    QiScalar.length_concave hcY hvY.convexOn hzero
  have hbd : ∀ᵐ r∂intervalLaw x y, Y r∈Icc 0 M := by
    unfold intervalLaw; rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun r hr=>(lo r ⟨hr.1.le,hr.2⟩).2
  have hZY : skew Y (intervalLaw x y) 0=0 := by
    change skew (fun r=>-c+z r) (intervalLaw x y) 0=0
    rwa [shift_skew (-c) (interval_full hc hxy) (interval_full hcY hxy) (interval_law_ne hxy)]
  have he := support_of_zero kh (interval_full hcY hxy) (interval_law_ne hxy)
    hcY.measurable hM hbd hcdf hZY
  have Hbd := ae_le_interval hxy hcY he
  have hch := QiScalar.strict_chord hxy hcY hvY
  have mm : mean Y (intervalLaw x y) 0 = (∫r in x..y,Y r)/(y-x) := by
    rw [mean,rat_at0,interval_law_mass hxy]
    unfold intervalLaw
    rw [←intervalIntegral.integral_of_le hxy.le]
    simp
  rw [mm] at Hbd
  have Hx := (le_div_iff₀ (sub_pos.mpr hxy)).mp (show Y x ≤ (2*(∫r in x..y,Y r))/(y-x) by
    rw [mul_div_assoc]; exact Hbd x hx)
  have Hy := (le_div_iff₀ (sub_pos.mpr hxy)).mp (show Y y ≤ (2*(∫r in x..y,Y r))/(y-x) by
    rw [mul_div_assoc]; exact Hbd y hy)
  rcases nz with h|h
  · rw [h,zero_add] at hch; nlinarith
  · rw [h,add_zero] at hch; nlinarith
end Qi
