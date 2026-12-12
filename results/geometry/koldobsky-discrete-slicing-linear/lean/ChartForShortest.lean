import Primitive
import UnimodularVolume

open MeasureTheory
namespace KoldobskySplit

def dotLin {R : Type*} [CommRing R] {n : ℕ} (u : Fin n → R) :
    (Fin n → R) →ₗ[R] R := ∑ i, u i • LinearMap.proj i

@[simp] theorem dotLin_apply {R : Type*} [CommRing R] {n : ℕ} (u x : Fin n → R) :
    dotLin u x = ∑ i, u i * x i := by
  simp [dotLin, LinearMap.sum_apply, smul_eq_mul]

theorem realify_squareChart_zero (n : ℕ) (u z : Fin (n+1) → ℤ)
    (hz : dotLin u z = 1) (x : Fin (n+1) → ℝ) :
    realify (squareChart n (dotLin u) z hz) x 0 =
      dotLin (fun i => (u i : ℝ)) x := by
  let e := squareChart n (dotLin u) z hz
  let L : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (realify e).toLinearMap
  have he : L = dotLin (fun i => (u i : ℝ)) := by
    apply (Pi.basisFun ℝ (Fin (n+1))).ext
    intro i
    have hc : (Pi.basisFun ℝ (Fin (n+1))) i =
        fun j => ((((Pi.single (M := fun _ : Fin (n+1) => ℤ) i (1 : ℤ))) j : ℤ) : ℝ) := by
      ext j
      simp [Pi.basisFun_apply, Pi.single_apply]
    rw [hc]
    change realify e (fun j => ((((Pi.single (M := fun _ : Fin (n+1) => ℤ) i (1 : ℤ))) j : ℤ) : ℝ)) 0 = _
    rw [realify_apply_cast]
    simp [e, Pi.single_apply, mul_ite]
  exact LinearMap.congr_fun he x

theorem chart_for_shortest_body_normal (n : ℕ)
    (K : Set (KoldobskyPrim.RP (n+1))) (u₀ : KoldobskyPrim.ZP (n+1)) (hu₀ : u₀ ≠ 0)
    (r : ℝ) (hr : 0 < r) (hball : Metric.ball 0 r ⊆ K) (p : KoldobskyPrim.RP (n+1) → ℝ)
    (hp : ∀ u, IsLUB (KoldobskyPrim.supportDot u '' K) (p u)) :
    ∃ (u : Fin (n+1) → ℤ) (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ)),
      u ≠ 0 ∧
      (∀ a : Fin (n+1) → ℤ, a ≠ 0 →
        p (KoldobskyPrim.lift u) ≤ p (KoldobskyPrim.lift a)) ∧
      (∀ x, e x 0 = dotLin u x) ∧
      (∀ x, realify e x 0 = dotLin (fun i => (u i : ℝ)) x) ∧
      Measure.map (realify e) volume = (volume : Measure (Fin (n+1) → ℝ)) := by
  obtain ⟨u,hu,hmin,z,hz⟩ := KoldobskyPrim.shortest_body_normal K u₀ hu₀ r hr hball p hp
  have hz' : dotLin u z = 1 := by simpa [KoldobskyPrim.zp] using hz
  exact ⟨u, squareChart n (dotLin u) z hz', hu, hmin, squareChart_zero n _ _ _,
    realify_squareChart_zero n _ _ _, realify_volume _⟩

#print axioms chart_for_shortest_body_normal
end KoldobskySplit
