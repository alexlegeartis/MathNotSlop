import ActualHalfWidth
open MeasureTheory Set
open scoped Topology ENNReal Pointwise
namespace KoldobskySplit

structure IsSymmetricBody {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (K : Set V) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  sym : ∀ x ∈ K, -x ∈ K
  interior_nonempty : (interior K).Nonempty

theorem chart_image_body {n : ℕ} (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ))
    (K : Set (Fin (n+1) → ℝ)) (h : IsSymmetricBody K) :
    IsSymmetricBody (productChart e '' K) := by
  let g := pairLin e
  have he : productChart e '' K = g '' K := Set.image_congr (fun x _ => (pairLin_apply e x).symm)
  rw [he]
  refine ⟨h.compact.image g.toContinuousLinearEquiv.continuous, h.convex.linear_image g.toLinearMap, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,h.sym _ hx, map_neg _ _⟩
  · obtain ⟨r, hr, hball⟩ := origin_ball K h.convex h.sym h.interior_nonempty
    have hKn : K ∈ 𝓝 (0 : Fin (n+1) → ℝ) := Metric.mem_nhds_iff.mpr ⟨r,hr,hball⟩
    have hh : g '' K ∈ 𝓝 (0 : ℝ × (Fin n → ℝ)) := by
      simpa using g.toContinuousLinearEquiv.toHomeomorph.isOpenMap.image_mem_nhds hKn
    exact ⟨0, mem_interior_iff_mem_nhds.mpr hh⟩

theorem chart_section_body {n : ℕ} (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ))
    (K : Set (Fin (n+1) → ℝ)) (h : IsSymmetricBody K) :
    IsSymmetricBody (fiber (productChart e '' K) 0) := by
  let S := productChart e '' K
  let B := fiber S 0
  have hS : IsSymmetricBody S := chart_image_body e K h
  let j : (Fin n → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) := (0 : (Fin n → ℝ) →ₗ[ℝ] ℝ).prod LinearMap.id
  have hbc : Convex ℝ B := hS.convex.linear_preimage j
  have hbs : ∀ y ∈ B, -y ∈ B := by
    intro y hy
    change (0,-y) ∈ S
    simpa using hS.sym (0,y) hy
  have hBk : IsCompact B := by
    have hp : B = Prod.snd '' (S ∩ {y | y.1 = 0}) := by
      ext x
      constructor
      · intro hx
        exact ⟨(0,x), ⟨hx,rfl⟩, rfl⟩
      · rintro ⟨⟨t,y⟩,⟨hy,ht⟩,rfl⟩
        change t = 0 at ht
        cases ht
        exact hy
    rw [hp]
    exact (hS.compact.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  have hSn : S ∈ 𝓝 (0 : ℝ × (Fin n → ℝ)) := by
    obtain ⟨r,hr,hrK⟩ := origin_ball K h.convex h.sym h.interior_nonempty
    have hKn : K ∈ 𝓝 (0 : Fin (n+1) → ℝ) := Metric.mem_nhds_iff.mpr ⟨r,hr,hrK⟩
    let g := pairLin e
    have he : S = g '' K := Set.image_congr (fun x _ => (pairLin_apply e x).symm)
    rw [he]
    simpa using g.toContinuousLinearEquiv.toHomeomorph.isOpenMap.image_mem_nhds hKn
  have hj : Continuous fun y : (Fin n → ℝ) => ((0 : ℝ), y) :=
    continuous_const.prodMk continuous_id
  have hBn : B ∈ 𝓝 (0 : Fin n → ℝ) := hj.continuousAt.preimage_mem_nhds hSn
  exact ⟨hBk,hbc,hbs,⟨0, mem_interior_iff_mem_nhds.mpr hBn⟩⟩

#print axioms chart_section_body
end KoldobskySplit
