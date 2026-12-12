import ChartForShortest
import FiberBound

open MeasureTheory Set
open scoped ENNReal
namespace KoldobskySplit

noncomputable def productChart {n : ℕ} (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ)) :
    (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  ({ toEquiv := (realify e).toEquiv
     measurable_toFun := (realify e).toLinearMap.continuous_on_pi.measurable
     measurable_invFun := (realify e).symm.toLinearMap.continuous_on_pi.measurable } :
     (Fin (n+1) → ℝ) ≃ᵐ (Fin (n+1) → ℝ)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)

@[simp] theorem productChart_fst {n : ℕ}
    (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ)) (x : Fin (n+1) → ℝ) :
    (productChart e x).1 = realify e x 0 := rfl

theorem productChart_preserving {n : ℕ}
    (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ)) :
    MeasurePreserving (productChart e) := by
  apply MeasurePreserving.comp (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
  exact ⟨(realify e).toLinearMap.continuous_on_pi.measurable, realify_volume e⟩

theorem productChart_volume {n : ℕ}
    (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ))
    (K : Set (Fin (n+1) → ℝ)) :
    volume (productChart e '' K) = volume K := by
  rw [← (productChart_preserving e).map_eq, (productChart e).map_apply]
  simp

theorem chart_slab_bound {n : ℕ} (u z : Fin (n+1) → ℤ) (hz : dotLin u z = 1)
    (K : Set (Fin (n+1) → ℝ)) (hK : MeasurableSet K) (a b : ℝ)
    (hw : ∀ x ∈ K, dotLin (fun i => (u i : ℝ)) x ∈ Icc a b)
    (hmax : ∀ t,
      volume (fiber (productChart (squareChart n (dotLin u) z hz) '' K) t) ≤
      volume (fiber (productChart (squareChart n (dotLin u) z hz) '' K) 0)) :
    volume K ≤
      volume (fiber (productChart (squareChart n (dotLin u) z hz) '' K) 0) *
        ENNReal.ofReal (b - a) := by
  let e := squareChart n (dotLin u) z hz
  rw [← productChart_volume e K]
  apply product_volume_le_central_mul_interval _ ((productChart e).measurableEmbedding.measurableSet_image.2 hK)
  · intro t ht
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hx
    have hh := congrArg Prod.fst hxy
    simp only [productChart_fst, e, realify_squareChart_zero] at hh
    exact ht (hh ▸ hw y hy)
  · exact hmax
#print axioms chart_slab_bound
end KoldobskySplit
