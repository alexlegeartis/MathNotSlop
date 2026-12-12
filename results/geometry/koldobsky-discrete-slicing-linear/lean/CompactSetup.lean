import SmallWidth
import Mathlib.Analysis.Convex.Topology

open MeasureTheory Set
namespace KoldobskySplit

theorem finite_lattice_of_compact {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K) :
    Finite {x : Fin d → ℤ // liftZ x ∈ K} := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let Box := {t : ℤ // t ∈ Finset.Icc ⌈-r⌉ ⌊r⌋}
  have hbox (x : {x : Fin d → ℤ // liftZ x ∈ K}) (i : Fin d) : x.val i ∈ Finset.Icc ⌈-r⌉ ⌊r⌋ := by
    have h : ‖liftZ x.val‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr x.property
    have h' : |(x.val i : ℝ)| ≤ r := by
      simpa [liftZ, Real.norm_eq_abs] using (norm_le_pi_norm (liftZ x.val) i).trans h
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (abs_le.mp h').1, Int.le_floor.mpr (abs_le.mp h').2⟩
  let f (x : {x : Fin d → ℤ // liftZ x ∈ K}) : Fin d → Box :=
    fun i => ⟨x.val i, hbox x i⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  exact funext fun i => congrArg (fun z : Fin d → Box => (z i).val) he

theorem finite_section_of_compact {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K)
    (u : (Fin d → ℤ) →ₗ[ℤ] ℤ) :
    Finite {x : Fin d → ℤ // liftZ x ∈ K ∧ u x = 0} := by
  letI := finite_lattice_of_compact K hK
  exact Finite.of_injective (fun x => (⟨x.val,x.property.1⟩ : {x : Fin d → ℤ // liftZ x ∈ K}))
    (fun _ _ h => Subtype.ext (congrArg (fun y : {x : Fin d → ℤ // liftZ x ∈ K} => y.val) h))

noncomputable def supportOf {d : ℕ} (K : Set (Fin d → ℝ)) (u : Fin d → ℝ) : ℝ :=
  sSup (dotLin u '' K)

theorem supportOf_lub {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K) (hn : K.Nonempty)
    (u : Fin d → ℝ) : IsLUB (dotLin u '' K) (supportOf K u) := by
  have hh := hK.image (dotLin u).continuous_on_pi
  exact isLUB_csSup (hn.image _) hh.bddAbove

theorem symmetric_slab {d : ℕ} (K : Set (Fin d → ℝ)) (hK : IsCompact K) (hn : K.Nonempty)
    (hs : ∀ x ∈ K, -x ∈ K) (u : Fin d → ℝ) (x : Fin d → ℝ) (hx : x ∈ K) :
    dotLin u x ∈ Icc (-supportOf K u) (supportOf K u) := by
  have h := supportOf_lub K hK hn u
  constructor
  · have H := h.1 (mem_image_of_mem (dotLin u) (hs x hx))
    rw [map_neg] at H
    linarith
  · exact h.1 (mem_image_of_mem (dotLin u) hx)

theorem origin_ball {d : ℕ} (K : Set (Fin d → ℝ)) (hconv : Convex ℝ K)
    (hs : ∀ x ∈ K, -x ∈ K) (hi : (interior K).Nonempty) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ K := by
  obtain ⟨x,hx⟩ := hi
  have H := hconv.combo_interior_self_mem_interior hx (hs x (interior_subset hx))
    (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : (1/2 : ℝ) • x + (1/2 : ℝ) • (-x) = 0 := by simp
  rw [heq] at H
  exact Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp H)

theorem shortest_for_body (n : ℕ) (K : Set (Fin (n+1) → ℝ)) (hk : IsCompact K)
    (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K) (hi : (interior K).Nonempty) :
    ∃ (v z : Fin (n+1) → ℤ), v ≠ 0 ∧ dotLin v z = 1 ∧
      (∀ a : Fin (n+1) → ℤ, a ≠ 0 → supportOf K (liftZ v) ≤ supportOf K (liftZ a)) ∧
      (∀ x ∈ K, dotLin (liftZ v) x ∈ Icc (-supportOf K (liftZ v)) (supportOf K (liftZ v))) := by
  obtain ⟨r, hr, hball⟩ := origin_ball K hc hs hi
  let e : Fin (n+1) → ℤ := fun _ => 1
  have hne : e ≠ 0 := by
    intro he
    have hh := congrFun he 0
    simp [e] at hh
  have hn : K.Nonempty := hi.mono interior_subset
  have hup (u : Fin (n+1) → ℝ) :
      IsLUB (KoldobskyPrim.supportDot u '' K) (supportOf K u) := by
    have heq : KoldobskyPrim.supportDot u = dotLin u := by funext x; simp [KoldobskyPrim.supportDot]
    rw [heq]
    exact supportOf_lub K hk hn u
  obtain ⟨v,hv,hm,z,hz⟩ := KoldobskyPrim.shortest_body_normal K e hne r hr hball (supportOf K) hup
  exact ⟨v,z,hv,by simpa [KoldobskyPrim.zp] using hz, hm,symmetric_slab K hk hn hs (liftZ v)⟩

#print axioms shortest_for_body

end KoldobskySplit
