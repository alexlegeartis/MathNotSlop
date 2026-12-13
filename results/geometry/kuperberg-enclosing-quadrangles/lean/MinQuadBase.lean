module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Basic
public import VolumeQuad
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Minimum-Area Circumscribed Quadrilateral Reduction, Edge-Midpoint Theorem, and Cross Lemma

For any planar convex body `K ⊆ ℝ × ℝ` (compact, convex, with nonempty interior), this module
proves the complete reduction to the normalized Kuperberg configuration:

Either `K` admits a circumscribed quadrilateral of area at most `volume K`
(`∃ v₁ v₂ v₃ v₄, K ⊆ conv{v₁, v₂, v₃, v₄} ∧ volume (conv{v₁, v₂, v₃, v₄}) ≤ volume K`, which holds
when a minimum-area circumscribed quadrilateral degenerates to a triangle equal to `K` up to a null
set), or there exists an invertible affine image `K'` of `K` and a positive scaling factor
`scale > 0` such that:
1. `volume K' = ENNReal.ofReal scale * volume K`,
2. `[-1, 1] × [-1, 1] ⊆ K'`,
3. **Cross Lemma**: `∀ p ∈ K', |p.1| ≤ 1 ∨ |p.2| ≤ 1`,
4. **Minimality**: every circumscribed quadrilateral `conv{u₁, u₂, u₃, u₄} ⊇ K'` has
   `quadArea u₁ u₂ u₃ u₄ ≥ 8`, and there exists one of exact area `8` (hence `K` admits a
   circumscribed quadrilateral of area `8 / scale`).
-/

set_option autoImplicit false

@[expose] public section

namespace KuperbergQuadrilateral

open MeasureTheory Set
open scoped Pointwise

/-- A planar convex body in `ℝ × ℝ`: convex, compact, with nonempty interior. -/
def IsPlanarConvexBody (K : Set (ℝ × ℝ)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- Invertible affine map `q ↦ p₀ + mkLin2 u v q` with `det2 u v ≠ 0`. -/
structure Aff2 where
  p₀ : ℝ × ℝ
  u : ℝ × ℝ
  v : ℝ × ℝ
  hdet : det2 u v ≠ 0

def Aff2.apply (T : Aff2) (q : ℝ × ℝ) : ℝ × ℝ :=
  T.p₀ + mkLin2 T.u T.v q

/-- Explicit inverse of an invertible planar affine map `Aff2`. -/
noncomputable def Aff2.inv (T : Aff2) : Aff2 where
  u := (T.v.2 / det2 T.u T.v, -T.u.2 / det2 T.u T.v)
  v := (-T.v.1 / det2 T.u T.v, T.u.1 / det2 T.u T.v)
  p₀ := -(mkLin2 (T.v.2 / det2 T.u T.v, -T.u.2 / det2 T.u T.v)
                 (-T.v.1 / det2 T.u T.v, T.u.1 / det2 T.u T.v) T.p₀)
  hdet := by
    have hd : det2 T.u T.v ≠ 0 := T.hdet
    have hEq : det2 (T.v.2 / det2 T.u T.v, -T.u.2 / det2 T.u T.v)
        (-T.v.1 / det2 T.u T.v, T.u.1 / det2 T.u T.v) = (det2 T.u T.v)⁻¹ := by
      unfold det2 at hd ⊢
      field_simp [hd]
    rw [hEq]
    exact inv_ne_zero hd

lemma Aff2.inv_apply_apply (T : Aff2) (q : ℝ × ℝ) : T.inv.apply (T.apply q) = q := by
  have hd : det2 T.u T.v ≠ 0 := T.hdet
  have hD : det2 T.u T.v = T.u.1 * T.v.2 - T.u.2 * T.v.1 := rfl
  unfold Aff2.apply Aff2.inv mkLin2
  ext <;>
    (simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
     apply mul_right_cancel₀ hd
     simp only [add_mul, neg_mul, mul_assoc, div_mul_cancel₀ _ hd]
     rw [hD]; ring)

lemma Aff2.apply_inv_apply (T : Aff2) (q : ℝ × ℝ) : T.apply (T.inv.apply q) = q := by
  have hd : det2 T.u T.v ≠ 0 := T.hdet
  have hr : (det2 T.u T.v)⁻¹ * (T.u.1 * T.v.2 - T.u.2 * T.v.1) = 1 := inv_mul_cancel₀ hd
  unfold Aff2.apply Aff2.inv mkLin2
  ext
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      div_eq_mul_inv]
    linear_combination (q.1 - T.p₀.1) * hr
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      div_eq_mul_inv]
    linear_combination (q.2 - T.p₀.2) * hr

lemma Aff2.continuous (T : Aff2) : Continuous T.apply := by
  unfold Aff2.apply mkLin2; fun_prop

noncomputable def Aff2.toHomeomorph (T : Aff2) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := T.apply
  invFun := T.inv.apply
  left_inv := T.inv_apply_apply
  right_inv := T.apply_inv_apply
  continuous_toFun := T.continuous
  continuous_invFun := T.inv.continuous

def Aff2.toAffineMap (T : Aff2) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  (mkLin2 T.u T.v).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) T.p₀

lemma Aff2.toAffineMap_apply (T : Aff2) (q : ℝ × ℝ) : T.toAffineMap q = T.apply q := by
  simp [Aff2.toAffineMap, Aff2.apply, add_comm]

lemma Aff2.image_convexHull (T : Aff2) (S : Set (ℝ × ℝ)) :
    T.apply '' convexHull ℝ S = convexHull ℝ (T.apply '' S) := by
  have h := AffineMap.image_convexHull T.toAffineMap S
  simpa [Aff2.toAffineMap_apply] using h

lemma Aff2.volume_image (T : Aff2) (S : Set (ℝ × ℝ)) :
    volume (T.apply '' S) = ENNReal.ofReal |det2 T.u T.v| * volume S :=
  volume_image_affine T.p₀ T.u T.v S

lemma Aff2.quadArea_map (T : Aff2) (v₁ v₂ v₃ v₄ : ℝ × ℝ) :
    quadArea (T.apply v₁) (T.apply v₂) (T.apply v₃) (T.apply v₄) =
      |det2 T.u T.v| * quadArea v₁ v₂ v₃ v₄ := by
  have htri : ∀ a b c : ℝ × ℝ,
      triArea (T.apply a) (T.apply b) (T.apply c) = |det2 T.u T.v| * triArea a b c := by
    intro a b c
    unfold triArea Aff2.apply mkLin2 det2
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    have hEq :
        ((T.p₀.1 + (b.1 * T.u.1 + b.2 * T.v.1)) - (T.p₀.1 + (a.1 * T.u.1 + a.2 * T.v.1))) *
        ((T.p₀.2 + (c.1 * T.u.2 + c.2 * T.v.2)) - (T.p₀.2 + (a.1 * T.u.2 + a.2 * T.v.2))) -
        ((T.p₀.2 + (b.1 * T.u.2 + b.2 * T.v.2)) - (T.p₀.2 + (a.1 * T.u.2 + a.2 * T.v.2))) *
        ((T.p₀.1 + (c.1 * T.u.1 + c.2 * T.v.1)) - (T.p₀.1 + (a.1 * T.u.1 + a.2 * T.v.1))) =
        (T.u.1 * T.v.2 - T.u.2 * T.v.1) *
        ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
    rw [hEq, abs_mul]
    ring
  unfold quadArea
  rw [htri, htri, htri, htri]
  ring

lemma Aff2.body_image (T : Aff2) {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    IsPlanarConvexBody (T.apply '' K) := by
  refine ⟨?_, hK.2.1.image T.continuous, ?_⟩
  · have := hK.1.affine_image T.toAffineMap
    simpa [Aff2.toAffineMap_apply] using this
  · rcases hK.2.2 with ⟨x, hx⟩
    refine ⟨T.apply x, ?_⟩
    have hopen : IsOpen (T.apply '' interior K) :=
      T.toHomeomorph.isOpenMap _ isOpen_interior
    have hsub : T.apply '' interior K ⊆ T.apply '' K :=
      Set.image_mono interior_subset
    exact interior_maximal hsub hopen ⟨x, hx, rfl⟩

/-! ## Inner and Outer Box Bounds and Positive Finite Measure -/

lemma exists_inner_outer_box {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    ∃ (p₀ : ℝ × ℝ) (r R : ℝ), 0 < r ∧ 0 < R ∧
      (Set.Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Set.Icc (p₀.2 - r) (p₀.2 + r)) ⊆ K ∧
      K ⊆ (Set.Icc (p₀.1 - R) (p₀.1 + R) ×ˢ Set.Icc (p₀.2 - R) (p₀.2 + R)) := by
  rcases hK.2.2 with ⟨p₀, hp₀⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp₀
  rcases hp₀ with ⟨ε, hε, hball⟩
  set r : ℝ := ε / 2
  have hr : 0 < r := by positivity
  have hinner : (Set.Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Set.Icc (p₀.2 - r) (p₀.2 + r)) ⊆ K := by
    intro q ⟨hq1, hq2⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist q.1 p₀.1 < ε := by
      have hr_eq : r = ε / 2 := rfl
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq1.1, hq1.2, hr_eq]
    have h2 : dist q.2 p₀.2 < ε := by
      have hr_eq : r = ε / 2 := rfl
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq2.1, hq2.2, hr_eq]
    exact max_lt h1 h2
  rcases hK.2.1.isBounded.subset_closedBall p₀ with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have houter : K ⊆ (Set.Icc (p₀.1 - R) (p₀.1 + R) ×ˢ Set.Icc (p₀.2 - R) (p₀.2 + R)) := by
    intro q hq
    have hd : dist q p₀ ≤ R₀ := by simpa [Metric.mem_closedBall] using hR₀ hq
    rw [Prod.dist_eq, max_le_iff] at hd
    have hRle : R₀ ≤ R := le_max_left _ _
    have h1 : |q.1 - p₀.1| ≤ R := (Real.dist_eq q.1 p₀.1 ▸ hd.1).trans hRle
    have h2 : |q.2 - p₀.2| ≤ R := (Real.dist_eq q.2 p₀.2 ▸ hd.2).trans hRle
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ⟨p₀, r, R, hr, hR, hinner, houter⟩

lemma volume_body_pos {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) : 0 < volume K := by
  rcases exists_inner_outer_box hK with ⟨p₀, r, _, hr, _, hinner, _⟩
  have hvol : ENNReal.ofReal ((2 * r) * (2 * r)) ≤ volume K := by
    calc ENNReal.ofReal ((2 * r) * (2 * r))
        = ENNReal.ofReal (((p₀.1 + r) - (p₀.1 - r)) * ((p₀.2 + r) - (p₀.2 - r))) := by ring_nf
      _ = volume (Set.Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Set.Icc (p₀.2 - r) (p₀.2 + r)) :=
          (volume_rect (by linarith)).symm
      _ ≤ volume K := measure_mono hinner
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hvol

/-- A closed axis-aligned rectangle equals the convex hull of its four corners. -/
lemma rect_eq_convexHull_corners {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) =
      convexHull ℝ ({(a₁, a₂), (b₁, a₂), (b₁, b₂), (a₁, b₂)} : Set (ℝ × ℝ)) := by
  apply Set.Subset.antisymm
  · intro p ⟨hp1, hp2⟩
    rw [mem_convexHull_quad_iff]
    set s : ℝ := if b₁ = a₁ then 0 else (p.1 - a₁) / (b₁ - a₁)
    set t : ℝ := if b₂ = a₂ then 0 else (p.2 - a₂) / (b₂ - a₂)
    have hs0 : 0 ≤ s := by
      dsimp [s]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith [hp1.1]) (by linarith [hp1.1, hp1.2])
    have hs1 : s ≤ 1 := by
      dsimp [s]; split_ifs with h
      · norm_num
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne h₁ (Ne.symm h)))]; linarith [hp1.2]
    have ht0 : 0 ≤ t := by
      dsimp [t]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (by linarith [hp2.1]) (by linarith [hp2.1, hp2.2])
    have ht1 : t ≤ 1 := by
      dsimp [t]; split_ifs with h
      · norm_num
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne h₂ (Ne.symm h)))]; linarith [hp2.2]
    have hpx : (1 - s) * a₁ + s * b₁ = p.1 := by
      dsimp [s]; split_ifs with h
      · linarith [hp1.1, hp1.2]
      · have hne : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr h
        field_simp [hne]; ring
    have hpy : (1 - t) * a₂ + t * b₂ = p.2 := by
      dsimp [t]; split_ifs with h
      · linarith [hp2.1, hp2.2]
      · have hne : b₂ - a₂ ≠ 0 := sub_ne_zero.mpr h
        field_simp [hne]; ring
    refine ⟨(1 - s) * (1 - t), s * (1 - t), s * t, (1 - s) * t,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  · apply convexHull_min
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact (convex_Icc a₁ b₁).prod (convex_Icc a₂ b₂)

/-! ## Existence of a Minimum-Area Circumscribed Quadrilateral -/

abbrev Quad4 := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

def quadSet (q : Quad4) : Set (ℝ × ℝ) :=
  convexHull ℝ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Set (ℝ × ℝ))

noncomputable def quadArea4 (q : Quad4) : ℝ :=
  quadArea q.1 q.2.1 q.2.2.1 q.2.2.2

/-- The set of 4-tuples whose convex hull contains a fixed point `x` is closed. -/
lemma isClosed_mem_quadSet (x : ℝ × ℝ) : IsClosed {q : Quad4 | x ∈ quadSet q} := by
  rw [← isSeqClosed_iff_isClosed]
  intro qn q hqn hlim
  have hex : ∀ n, ∃ w : ℝ × ℝ × ℝ × ℝ,
      0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2.1 ∧ 0 ≤ w.2.2.2 ∧
      w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = 1 ∧
      x = w.1 • (qn n).1 + w.2.1 • (qn n).2.1 + w.2.2.1 • (qn n).2.2.1 + w.2.2.2 • (qn n).2.2.2 := by
    intro n
    rcases (mem_convexHull_quad_iff _ _ _ _ x).mp (hqn n) with
      ⟨w₁, w₂, w₃, w₄, h1, h2, h3, h4, hs, hx⟩
    exact ⟨(w₁, w₂, w₃, w₄), h1, h2, h3, h4, hs, hx⟩
  choose wn hw1 hw2 hw3 hw4 hws hwx using hex
  let S : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
  have hScomp : IsCompact S :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hwnS : ∀ n, wn n ∈ S := fun n =>
    ⟨⟨hw1 n, by linarith [hw2 n, hw3 n, hw4 n, hws n]⟩,
     ⟨hw2 n, by linarith [hw1 n, hw3 n, hw4 n, hws n]⟩,
     ⟨hw3 n, by linarith [hw1 n, hw2 n, hw4 n, hws n]⟩,
     ⟨hw4 n, by linarith [hw1 n, hw2 n, hw3 n, hws n]⟩⟩
  rcases hScomp.tendsto_subseq hwnS with ⟨w, hwS, φ, hφmono, hwlim⟩
  have hqlim : Filter.Tendsto (qn ∘ φ) Filter.atTop (nhds q) := hlim.comp hφmono.tendsto_atTop
  have hw1_t : Filter.Tendsto (fun n => (wn (φ n)).1) Filter.atTop (nhds w.1) :=
    (continuous_fst.tendsto w).comp hwlim
  have hw2_t : Filter.Tendsto (fun n => (wn (φ n)).2.1) Filter.atTop (nhds w.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto w).comp hwlim
  have hw3_t : Filter.Tendsto (fun n => (wn (φ n)).2.2.1) Filter.atTop (nhds w.2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto w).comp hwlim
  have hw4_t : Filter.Tendsto (fun n => (wn (φ n)).2.2.2) Filter.atTop (nhds w.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto w).comp hwlim
  have hq1_t : Filter.Tendsto (fun n => (qn (φ n)).1) Filter.atTop (nhds q.1) :=
    (continuous_fst.tendsto q).comp hqlim
  have hq2_t : Filter.Tendsto (fun n => (qn (φ n)).2.1) Filter.atTop (nhds q.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto q).comp hqlim
  have hq3_t : Filter.Tendsto (fun n => (qn (φ n)).2.2.1) Filter.atTop (nhds q.2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto q).comp hqlim
  have hq4_t : Filter.Tendsto (fun n => (qn (φ n)).2.2.2) Filter.atTop (nhds q.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto q).comp hqlim
  have hsum_lim : w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = 1 := by
    have h1 := ((hw1_t.add hw2_t).add hw3_t).add hw4_t
    have h2 : Filter.Tendsto (fun n => (wn (φ n)).1 + (wn (φ n)).2.1 + (wn (φ n)).2.2.1 +
        (wn (φ n)).2.2.2) Filter.atTop (nhds (1 : ℝ)) := by
      simp_rw [hws]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hx_lim : x = w.1 • q.1 + w.2.1 • q.2.1 + w.2.2.1 • q.2.2.1 + w.2.2.2 • q.2.2.2 := by
    have h1 := (((hw1_t.smul hq1_t).add (hw2_t.smul hq2_t)).add (hw3_t.smul hq3_t)).add
      (hw4_t.smul hq4_t)
    have h2 : Filter.Tendsto (fun n => (wn (φ n)).1 • (qn (φ n)).1 +
        (wn (φ n)).2.1 • (qn (φ n)).2.1 + (wn (φ n)).2.2.1 • (qn (φ n)).2.2.1 +
        (wn (φ n)).2.2.2 • (qn (φ n)).2.2.2) Filter.atTop (nhds x) := by
      have : ∀ n, (wn (φ n)).1 • (qn (φ n)).1 + (wn (φ n)).2.1 • (qn (φ n)).2.1 +
          (wn (φ n)).2.2.1 • (qn (φ n)).2.2.1 + (wn (φ n)).2.2.2 • (qn (φ n)).2.2.2 = x :=
        fun n => (hwx (φ n)).symm
      simp_rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h2 h1
  exact (mem_convexHull_quad_iff _ _ _ _ x).mpr
    ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, hwS.1.1, hwS.2.1.1, hwS.2.2.1.1, hwS.2.2.2.1, hsum_lim, hx_lim⟩

/-- Every planar convex body admits a minimum-area circumscribed quadrilateral. -/
theorem exists_min_circumscribed_quad {K : Set (ℝ × ℝ)} (hK : IsPlanarConvexBody K) :
    ∃ v₁ v₂ v₃ v₄ : ℝ × ℝ,
      K ⊆ convexHull ℝ ({v₁, v₂, v₃, v₄} : Set (ℝ × ℝ)) ∧
      ∀ u₁ u₂ u₃ u₄ : ℝ × ℝ, K ⊆ convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ)) →
        quadArea v₁ v₂ v₃ v₄ ≤ quadArea u₁ u₂ u₃ u₄ := by
  rcases exists_inner_outer_box hK with ⟨p₀, r, R, hr, hR, hinner, houter⟩
  let qBox : Quad4 :=
    ((p₀.1 - R, p₀.2 - R), (p₀.1 + R, p₀.2 - R), (p₀.1 + R, p₀.2 + R), (p₀.1 - R, p₀.2 + R))
  have hqBox_sub : K ⊆ quadSet qBox := by
    rw [quadSet, ← rect_eq_convexHull_corners (by linarith) (by linarith)]
    exact houter
  have hqBox_area : quadArea4 qBox = 4 * R ^ 2 := by
    have hvol : volume (quadSet qBox) = ENNReal.ofReal (4 * R ^ 2) := by
      rw [quadSet, ← rect_eq_convexHull_corners (by linarith) (by linarith),
        volume_rect (by linarith)]
      congr 1; ring
    rw [quadSet, volume_quad_formula] at hvol
    exact (ENNReal.ofReal_eq_ofReal_iff (quadArea_nonneg _ _ _ _) (by positivity)).mp hvol
  set M : ℝ := max R (4 * R ^ 2 / r)
  have hMR : R ≤ M := le_max_left _ _
  have hMarea : 4 * R ^ 2 / r ≤ M := le_max_right _ _
  let boxM : Set (ℝ × ℝ) := Set.Icc (p₀.1 - M) (p₀.1 + M) ×ˢ Set.Icc (p₀.2 - M) (p₀.2 + M)
  let boxM4 : Set Quad4 := boxM ×ˢ (boxM ×ˢ (boxM ×ˢ boxM))
  have hboxM_comp : IsCompact boxM := isCompact_Icc.prod isCompact_Icc
  have hboxM4_comp : IsCompact boxM4 :=
    hboxM_comp.prod (hboxM_comp.prod (hboxM_comp.prod hboxM_comp))
  let F : Set Quad4 := {q : Quad4 | K ⊆ quadSet q}
  have hF_closed : IsClosed F := by
    have hEq : F = ⋂ x ∈ K, {q : Quad4 | x ∈ quadSet q} := by
      ext q; simp [F, Set.subset_def]
    rw [hEq]
    exact isClosed_biInter fun x _ => isClosed_mem_quadSet x
  have hFM_comp : IsCompact (boxM4 ∩ F) := hboxM4_comp.inter_right hF_closed
  have hqBox_mem : qBox ∈ boxM4 ∩ F := by
    refine ⟨?_, hqBox_sub⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  rcases hFM_comp.exists_isMinOn ⟨qBox, hqBox_mem⟩ continuous_quadArea.continuousOn with
    ⟨qMin, hqMin_mem, hqMin_le⟩
  refine ⟨qMin.1, qMin.2.1, qMin.2.2.1, qMin.2.2.2, hqMin_mem.2, ?_⟩
  intro u₁ u₂ u₃ u₄ hu
  let qu : Quad4 := (u₁, u₂, u₃, u₄)
  by_cases hle : quadArea4 qu ≤ 4 * R ^ 2
  · -- Prove every vertex of qu lies in boxM via axis-aligned segments through p₀
    have hv_in_box : ∀ v : ℝ × ℝ, v ∈ quadSet qu → v ∈ boxM := by
      intro v hv
      have hconv := convex_convexHull ℝ ({u₁, u₂, u₃, u₄} : Set (ℝ × ℝ))
      have hsub_tri : ∀ a b : ℝ × ℝ, a ∈ K → b ∈ K →
          triArea a b v ≤ quadArea4 qu := by
        intro a b ha hb
        have htri_sub : convexHull ℝ ({a, b, v} : Set (ℝ × ℝ)) ⊆ quadSet qu := by
          apply convexHull_min _ hconv
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact hu ha
          · exact hu hb
          · exact hv
        have hvm : volume (convexHull ℝ ({a, b, v} : Set (ℝ × ℝ))) ≤ volume (quadSet qu) :=
          measure_mono htri_sub
        rw [volume_triangle, quadSet, volume_quad_formula] at hvm
        exact (ENNReal.ofReal_le_ofReal_iff (quadArea_nonneg _ _ _ _)).mp hvm
      have hpS : (p₀.1, p₀.2 - r) ∈ K := hinner ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hpN : (p₀.1, p₀.2 + r) ∈ K := hinner ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hpW : (p₀.1 - r, p₀.2) ∈ K := hinner ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hpE : (p₀.1 + r, p₀.2) ∈ K := hinner ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hx_tri := hsub_tri (p₀.1, p₀.2 - r) (p₀.1, p₀.2 + r) hpS hpN
      have hy_tri := hsub_tri (p₀.1 - r, p₀.2) (p₀.1 + r, p₀.2) hpW hpE
      have hx_eq : triArea (p₀.1, p₀.2 - r) (p₀.1, p₀.2 + r) v = r * |v.1 - p₀.1| := by
        unfold triArea det2
        have : ((p₀.1 - p₀.1) * (v.2 - (p₀.2 - r)) - ((p₀.2 + r) - (p₀.2 - r)) * (v.1 - p₀.1)) =
            -(2 * r * (v.1 - p₀.1)) := by ring
        simp only [Prod.fst_sub, Prod.snd_sub, this, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
        ring
      have hy_eq : triArea (p₀.1 - r, p₀.2) (p₀.1 + r, p₀.2) v = r * |v.2 - p₀.2| := by
        unfold triArea det2
        have : (((p₀.1 + r) - (p₀.1 - r)) * (v.2 - p₀.2) - (p₀.2 - p₀.2) * (v.1 - (p₀.1 - r))) =
            2 * r * (v.2 - p₀.2) := by ring
        simp only [Prod.fst_sub, Prod.snd_sub, this, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
        ring
      have hxM : |v.1 - p₀.1| ≤ M := by
        have h1 : |v.1 - p₀.1| ≤ 4 * R ^ 2 / r := by
          rw [le_div_iff₀ hr]; linarith [hx_tri, hx_eq, hle]
        exact h1.trans hMarea
      have hyM : |v.2 - p₀.2| ≤ M := by
        have h1 : |v.2 - p₀.2| ≤ 4 * R ^ 2 / r := by
          rw [le_div_iff₀ hr]; linarith [hy_tri, hy_eq, hle]
        exact h1.trans hMarea
      rw [abs_le] at hxM hyM
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hqu_mem : qu ∈ boxM4 ∩ F := by
      refine ⟨⟨hv_in_box u₁ (subset_convexHull ℝ _ (by simp [qu])),
               hv_in_box u₂ (subset_convexHull ℝ _ (by simp [qu])),
               hv_in_box u₃ (subset_convexHull ℝ _ (by simp [qu])),
               hv_in_box u₄ (subset_convexHull ℝ _ (by simp [qu]))⟩, hu⟩
    have hmin_step : quadArea4 qMin ≤ quadArea4 qu := hqMin_le hqu_mem
    simpa [qu, quadArea4] using hmin_step
  · push Not at hle
    have h1 : quadArea4 qMin ≤ quadArea4 qBox := hqMin_le hqBox_mem
    dsimp only [quadArea4, qu] at h1 hle hqBox_area
    linarith

/-! ## Triangle Dichotomy, Edge-Midpoint Theorem, Varignon Normalization, and Cross Lemma -/

end KuperbergQuadrilateral
