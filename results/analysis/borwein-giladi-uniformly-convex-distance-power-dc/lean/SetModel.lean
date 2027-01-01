import Variation
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance
open Set Metric
open scoped RealInnerProductSpace
namespace BG
noncomputable section

def DCSet {E : Type*} [AddCommGroup E] [Module ℝ E] (C : Set E) : Prop :=
  ∃ A B : Set E, Convex ℝ A ∧ Convex ℝ B ∧ C=A\B

def DCRepresentable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) : Prop :=
  ∃ f h : E → ℝ, Continuous f ∧ Continuous h ∧
    ConvexOn ℝ univ f ∧ ConvexOn ℝ univ h ∧ (∀ x, 0≤f x-h x) ∧ C={x | f x-h x=0}

/-- Convex decomposition on some open norm ball, even without continuity requirements.
    Hence failure of this stronger property excludes local continuous DC. -/
def LocalDC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ) (x : E) : Prop :=
  ∃ r : ℝ, 0<r ∧ ∃ f h : E → ℝ,
    ConvexOn ℝ (ball x r) f ∧ ConvexOn ℝ (ball x r) h ∧
      ∀ y∈ball x r, F y=f y-h y

def UniformSmooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ u v : E, ‖u‖=1 → ‖v‖=1 →
    ∀ t : ℝ, 0<t → t<δ → ‖u+t•v‖+‖u-t•v‖-2 ≤ ε*t

section Projection
variable {E U : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [StrictConvexSpace ℝ U]

lemma norm_combo_le (x y : U) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    ‖a•x+b•y‖ ≤ a*‖x‖+b*‖y‖ := by
  calc
    ‖a•x+b•y‖ ≤ ‖a•x‖+‖b•y‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]

/-- Cylinder argument: a set whose projected points are on a strictly convex
    sphere, with distinct projections, is a DC set. No closed hull needed. -/
theorem dc_of_sphere_projection (P : E →ₗ[ℝ] U) (C : Set E)
    (hC : ∀ x∈C, ‖P x‖=1) (hinj : Set.InjOn P C) : DCSet C := by
  let D : Set E := {x | ‖P x‖≤1 ∧ (‖P x‖=1 → x∈C)}
  have hD : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    change ‖P x‖≤1 ∧ (‖P x‖=1 → x∈C) at hx
    change ‖P y‖≤1 ∧ (‖P y‖=1 → y∈C) at hy
    change ‖P (a•x+b•y)‖≤1 ∧ (‖P (a•x+b•y)‖=1 → a•x+b•y∈C)
    simp only [map_add,map_smul]
    have hn := norm_combo_le (P x) (P y) ha hb
    have hu : a*‖P x‖+b*‖P y‖≤1 := by nlinarith [mul_le_mul_of_nonneg_left hx.1 ha,mul_le_mul_of_nonneg_left hy.1 hb]
    refine ⟨hn.trans hu,?_⟩
    intro he
    rcases eq_or_lt_of_le ha with rfl|ha'
    · have hb1 : b=1 := by linarith
      simpa [hb1] using hy.2 (by simpa [hb1] using he)
    rcases eq_or_lt_of_le hb with rfl|hb'
    · have ha1 : a=1 := by linarith
      simpa [ha1] using hx.2 (by simpa [ha1] using he)
    have hx1 : ‖P x‖=1 := by
      by_contra hne
      have hh := lt_of_le_of_ne hx.1 hne
      have hh' := mul_lt_mul_of_pos_left hh ha'
      nlinarith [mul_le_mul_of_nonneg_left hy.1 hb]
    have hy1 : ‖P y‖=1 := by
      by_contra hne
      have hh := lt_of_le_of_ne hy.1 hne
      have hh' := mul_lt_mul_of_pos_left hh hb'
      nlinarith [mul_le_mul_of_nonneg_left hx.1 ha]
    have hxy : P x=P y := by
      by_contra hne
      have hm := combo_mem_ball_of_ne (z:=0) (r:=1)
        (mem_closedBall_zero_iff.mpr hx.1) (mem_closedBall_zero_iff.mpr hy.1) hne ha' hb' hab
      exact (lt_irrefl (1:ℝ)) (by simpa [mem_ball_zero_iff,he] using hm)
    have hxy' := hinj (hx.2 hx1) (hy.2 hy1) hxy
    subst y
    simpa [←add_smul,hab] using hx.2 hx1
  have hCD : C⊆D := fun x hx => ⟨(hC x hx).le,fun _ => hx⟩
  let A := convexHull ℝ C
  have hAD : A⊆D := convexHull_min hCD hD
  have hAc : Convex ℝ A := convex_convexHull _ _
  have hB : Convex ℝ (A\C) := by
    intro x hx y hy a b ha hb hab
    have hAx := hAD hx.1
    have hAy := hAD hy.1
    have hxl : ‖P x‖<1 := lt_of_le_of_ne hAx.1 (fun he => hx.2 (hAx.2 he))
    have hyl : ‖P y‖<1 := lt_of_le_of_ne hAy.1 (fun he => hy.2 (hAy.2 he))
    refine ⟨hAc hx.1 hy.1 ha hb hab,?_⟩
    intro hz
    have he := hC _ hz
    simp only [map_add,map_smul] at he
    have hn := norm_combo_le (P x) (P y) ha hb
    rcases eq_or_lt_of_le ha with rfl|ha'
    · have hb1 : b=1 := by linarith
      have he1 : ‖P y‖=1 := by simpa [hb1] using he
      exact (ne_of_lt hyl) he1
    · nlinarith [mul_lt_mul_of_pos_left hxl ha',mul_le_mul_of_nonneg_left hyl.le hb]
  refine ⟨A,A\C,hAc,hB,?_⟩
  ext x
  constructor
  · intro hx; exact ⟨subset_convexHull ℝ C hx,fun hr=>hr.2 hx⟩
  · intro hx
    by_contra hn
    exact hx.2 ⟨hx.1,hn⟩
end Projection

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def sqdist (C : Set H) (x : H) := (infDist x C)^2
def support (C : Set H) (x : H) := ‖x‖^2-sqdist C x

theorem support_ge {C : Set H} {c : H} (hc : c∈C) (x : H) :
    2 * inner ℝ x c - ‖c‖^2 ≤ support C x := by
  have hd := infDist_le_dist_of_mem (x:=x) hc
  rw [dist_eq_norm] at hd
  have hsq := pow_le_pow_left₀ infDist_nonneg hd 2
  rw [norm_sub_sq_real] at hsq
  unfold support sqdist
  linarith

theorem support_convex (C : Set H) (hC : C.Nonempty) : ConvexOn ℝ univ (support C) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let z := a•x+b•y
  let K := a*support C x+b*support C y
  change support C z ≤ K
  have hall (c : H) (hc : c∈C) : ‖z‖^2-K ≤ ‖z-c‖^2 := by
    have h1 := mul_le_mul_of_nonneg_left (support_ge hc x) ha
    have h2 := mul_le_mul_of_nonneg_left (support_ge hc y) hb
    rw [norm_sub_sq_real]
    unfold z K
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    nlinarith [congrArg (fun t : ℝ => t*‖c‖^2) hab]
  by_cases he : ‖z‖^2-K≤0
  · unfold support sqdist; nlinarith [sq_nonneg (infDist z C)]
  have he' : 0≤‖z‖^2-K := le_of_lt (lt_of_not_ge he)
  have hl : Real.sqrt (‖z‖^2-K) ≤ infDist z C := by
    apply (le_infDist hC).2
    intro c hc
    rw [dist_eq_norm]
    have h := hall c hc
    exact (Real.sqrt_le_iff).2 ⟨norm_nonneg _,h⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  rw [Real.sq_sqrt he'] at hsq
  unfold support sqdist
  linarith
theorem sqnorm_convex : ConvexOn ℝ univ (fun x : H => ‖x‖^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have h := norm_add_le (a•x) (b•y)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  calc
    _ ≤ (a*‖x‖+b*‖y‖)^2 := hh
    _ ≤ _ := by
      have H := congrArg (fun t : ℝ => t*(a*‖x‖^2+b*‖y‖^2)) hab
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖-‖y‖)),H]
theorem hilbert_dc_repr (C : Set H) (hC : IsClosed C) (hne : C.Nonempty) : DCRepresentable C := by
  refine ⟨fun x=>‖x‖^2,support C,by fun_prop,?_ ,sqnorm_convex,support_convex C hne,?_ ,?_⟩
  · unfold support sqdist
    exact (continuous_norm.pow 2).sub ((continuous_infDist_pt C).pow 2)
  · intro x; unfold support sqdist; nlinarith [sq_nonneg (infDist x C)]
  · ext x
    change x∈C ↔ ‖x‖^2 - support C x=0
    unfold support sqdist
    constructor
    · intro hx; rw [infDist_zero_of_mem hx]; ring
    · intro hx
      by_contra hn
      have h := (hC.notMem_iff_infDist_pos hne).1 hn
      nlinarith
end Hilbert

section Pull
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
theorem dc_repr_preimage (P : E →L[ℝ] U) {C : Set U}
    (hC : DCRepresentable C) : DCRepresentable (P ⁻¹' C) := by
  obtain ⟨f,h,hf,hh,hfc,hhc,hn,he⟩ := hC
  refine ⟨f∘P,h∘P,hf.comp P.continuous,hh.comp P.continuous,?_ ,?_ ,?_ ,?_⟩
  · simpa using hfc.comp_linearMap P.toLinearMap
  · simpa using hhc.comp_linearMap P.toLinearMap
  · exact fun x=>hn (P x)
  · rw [he]; rfl

theorem line_restrict {e : E} (he : ‖e‖=1) {F : E→ℝ} (hdc : LocalDC F 0) :
    LocalConvexDifference (fun t : ℝ=>F (t•e)) := by
  obtain ⟨r,hr,f,h,hfc,hhc,hF⟩ := hdc
  have hmem {t : ℝ} (ht : t∈Ioo (-r) r) : t•e∈ball (0:E) r := by
    rw [mem_ball_zero_iff,norm_smul,he,Real.norm_eq_abs,mul_one,abs_lt]
    exact ht
  refine ⟨r,hr,fun t=>f (t•e),fun t=>h (t•e),?_ ,?_ ,?_⟩
  · refine ⟨convex_Ioo _ _,?_⟩
    intro a ha b hb u v hu hv huv
    have H := hfc.2 (hmem ha) (hmem hb) hu hv huv
    simpa [smul_eq_mul,add_smul,mul_smul] using H
  · refine ⟨convex_Ioo _ _,?_⟩
    intro a ha b hb u v hu hv huv
    have H := hhc.2 (hmem ha) (hmem hb) hu hv huv
    simpa [smul_eq_mul,add_smul,mul_smul] using H
  · intro t ht; exact hF _ (hmem ht)
end Pull

end
end BG
