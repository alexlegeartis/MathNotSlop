import ChartHalfWidth
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Set
open scoped Topology
namespace KoldobskySplit

theorem real_functional_of_integer {n : ℕ} (f : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hg : ∀ x, g (liftZ x) = (f x : ℝ)) :
    ∃ a : Fin n → ℤ, f = dotLin a ∧ g = dotLin (liftZ a) := by
  let a : Fin n → ℤ := fun i => f ((Pi.basisFun ℤ (Fin n)) i)
  have he : f = dotLin a := by
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro i
    simp [Pi.basisFun_apply, Pi.single_apply, mul_ite, a]
  refine ⟨a,he,?_⟩
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro i
  have hc : (Pi.basisFun ℝ (Fin n)) i = liftZ ((Pi.basisFun ℤ (Fin n)) i) := by
    ext j
    simp [Pi.basisFun_apply, Pi.single_apply, liftZ]
  rw [hc, hg]
  simp [Pi.basisFun_apply, Pi.single_apply, mul_ite, a,liftZ]

noncomputable def pairLin {n : ℕ} (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ)) :
    (Fin (n+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin n → ℝ) :=
  (realify e).trans (Fin.consLinearEquiv ℝ (fun _ => ℝ)).symm

theorem pairLin_apply {n : ℕ} (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ))
    (x : Fin (n+1) → ℝ) : pairLin e x = productChart e x := rfl

theorem actual_chart_half {n : ℕ} (K : Set (Fin (n+1) → ℝ)) (hK : IsCompact K)
    (hC : Convex ℝ K) (hS : ∀ x ∈ K, -x ∈ K) (hI : (interior K).Nonempty)
    (u z : Fin (n+1) → ℤ) (hz : dotLin u z = 1)
    (hmin : ∀ w : Fin (n+1) → ℤ, w ≠ 0 → supportOf K (liftZ u) ≤ supportOf K (liftZ w))
    (a : Fin n → ℤ) (ha : a ≠ 0) :
    supportOf K (liftZ u)/2 ≤
      supportOf (fiber (productChart (squareChart n (dotLin u) z hz) '' K) 0) (liftZ a) := by
  let v := dotLin u
  let e := squareChart n v z hz
  let g := pairLin e
  let c := chart n v z hz
  let S := productChart e '' K
  let B := fiber S 0
  let s := supportOf K (liftZ u)
  let b := supportOf B (liftZ a)
  have ng : ∀ x, g x = productChart e x := pairLin_apply e
  have hsImage : S = g '' K := by exact Set.image_congr (fun x _ => (ng x).symm)
  have hkC : Convex ℝ S := by rw [hsImage]; exact hC.linear_image g.toLinearMap
  have hSn : S ∈ 𝓝 (0 : ℝ × (Fin n → ℝ)) := by
    obtain ⟨r, hr, hball⟩ := origin_ball K hC hS hI
    have hKn : K ∈ 𝓝 (0 : Fin (n+1) → ℝ) := Metric.mem_nhds_iff.mpr ⟨r,hr,hball⟩
    rw [hsImage]
    simpa using g.toContinuousLinearEquiv.toHomeomorph.isOpenMap.image_mem_nhds hKn
  have h0S : (0 : ℝ × (Fin n → ℝ)) ∈ S := mem_of_mem_nhds hSn
  have h0B : (0 : Fin n → ℝ) ∈ B := h0S
  have hkS : IsCompact S := by
    rw [hsImage]
    exact hK.image g.toContinuousLinearEquiv.continuous
  have hkB : IsCompact B := by
    have h : B = Prod.snd '' (S ∩ {y | y.1 = 0}) := by
      ext x
      constructor
      · intro hx
        exact ⟨(0,x), ⟨hx,rfl⟩, rfl⟩
      · rintro ⟨⟨t,y⟩,⟨hy,ht⟩,rfl⟩
        change t = 0 at ht
        cases ht
        exact hy
    rw [h]
    exact (hkS.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  have hs0 : 0 ≤ s := by
    have hzK : (0 : Fin (n+1) → ℝ) ∈ K := (origin_ball K hC hS hI).choose_spec.2
      (Metric.mem_ball_self (origin_ball K hC hS hI).choose_spec.1)
    have h := (supportOf_lub K hK ⟨0,hzK⟩ (liftZ u)).1 (mem_image_of_mem (dotLin _) hzK)
    simpa [s] using h
  have hbL := supportOf_lub B hkB ⟨0,h0B⟩ (liftZ a)
  have hb0 : 0 ≤ b := by
    have h := hbL.1 (mem_image_of_mem (dotLin _) h0B)
    simpa [b] using h
  apply half_width_product S hkC (absorbent_nhds_zero hSn) a s b hs0 hb0
  · intro y hy
    exact hbL.1 (mem_image_of_mem (dotLin _) (show y ∈ B from hy))
  · rintro x ⟨y,hy,rfl⟩
    rw [productChart_fst, realify_squareChart_zero]
    exact abs_le.mpr (symmetric_slab K hK (hI.mono interior_subset) hS _ _ hy)
  · intro m t ht
    let qZ : ℤ × (Fin n → ℤ) →ₗ[ℤ] ℤ :=
      m • LinearMap.fst ℤ ℤ (Fin n → ℤ) + (dotLin a).comp (LinearMap.snd ℤ ℤ (Fin n → ℤ))
    let qR : ℝ × (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      (m : ℝ) • LinearMap.fst ℝ ℝ (Fin n → ℝ) + (dotLin (liftZ a)).comp (LinearMap.snd ℝ ℝ (Fin n → ℝ))
    let fZ := qZ.comp (c.trans (LinearEquiv.prodComm ℤ (Fin n → ℤ) ℤ)).toLinearMap
    let fR := qR.comp g.toLinearMap
    have hcodec (x : Fin (n+1) → ℤ) : fR (liftZ x) = (fZ x : ℝ) := by
      change qR (g (liftZ x)) = _
      rw [ng, productChart_lift]
      simp [v,fZ,c,qR,qZ,liftZ]
    obtain ⟨w,hwZ,hwR⟩ := real_functional_of_integer fZ fR hcodec
    have hw : w ≠ 0 := by
      intro hw0
      have haf : ∃ i, a i ≠ 0 := by
        by_contra! h
        exact ha (funext h)
      obtain ⟨i,hi⟩ := haf
      let x := c.symm (Pi.single i 1, 0)
      have hd : fZ x = a i := by
        simp [fZ,qZ,x, Pi.single_apply,mul_ite]
      have hzero : fZ x = 0 := by simp [hwZ,hw0]
      exact hi (hd.symm.trans hzero)
    apply (hmin w hw).trans
    apply (supportOf_lub K hK (hI.mono interior_subset) (liftZ w)).2
    rintro _ ⟨x,hx,rfl⟩
    rw [← hwR]
    simpa [fR,qR,ng] using ht (productChart e x) (mem_image_of_mem _ hx)

#print axioms actual_chart_half
end KoldobskySplit
