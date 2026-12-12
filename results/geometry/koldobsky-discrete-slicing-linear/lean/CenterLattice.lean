import ChartSlab

open MeasureTheory Set
namespace KoldobskySplit

def liftZ {n : ℕ} (a : Fin n → ℤ) : Fin n → ℝ := fun i => a i

theorem productChart_lift {n : ℕ} (v : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ)
    (z : Fin (n+1) → ℤ) (hz : v z = 1) (x : Fin (n+1) → ℤ) :
    productChart (squareChart n v z hz) (liftZ x) =
      ((v x : ℝ), liftZ ((chart n v z hz x).1)) := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
    (realify (squareChart n v z hz) (fun i => (x i : ℝ))) = _
  rw [realify_apply_cast]
  apply Prod.ext
  · change (↑(squareChart n v z hz x 0) : ℝ) = ↑(v x)
    rw [squareChart_zero]
  · ext i
    change ((squareChart n v z hz x i.succ : ℤ) : ℝ) = _
    simp [squareChart, liftZ]

theorem center_mem_iff {n : ℕ} (v : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ)
    (z : Fin (n+1) → ℤ) (hz : v z = 1) (K : Set (Fin (n+1) → ℝ))
    (a : Fin n → ℤ) :
    liftZ ((chart n v z hz).symm (a, 0)) ∈ K ↔
      liftZ a ∈ fiber (productChart (squareChart n v z hz) '' K) 0 := by
  let e := productChart (squareChart n v z hz)
  let c := chart n v z hz
  have he : e (liftZ (c.symm (a, 0))) = (0, liftZ a) := by
    have hc := c.apply_symm_apply (a, 0)
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    change v (c.symm (a, 0)) = 0 at h2
    rw [show e (liftZ (c.symm (a, 0))) =
      ((v (c.symm (a, 0)) : ℝ), liftZ ((c (c.symm (a,0))).1)) from productChart_lift v z hz _]
    simp [h2]
  change _ ↔ (0, liftZ a) ∈ e '' K
  rw [← he, e.injective.mem_set_image]

noncomputable def centerLatticeEquiv {n : ℕ} (v : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ)
    (z : Fin (n+1) → ℤ) (hz : v z = 1) (K : Set (Fin (n+1) → ℝ)) :
    {x : Fin (n+1) → ℤ // liftZ x ∈ K ∧ v x = 0} ≃
      {a : Fin n → ℤ // liftZ a ∈ fiber (productChart (squareChart n v z hz) '' K) 0} := by
  let c := chart n v z hz
  let mapBack (a : Fin n → ℤ) : Fin (n+1) → ℤ := c.symm (a, 0)
  have hc0 (x : Fin (n+1) → ℤ) (h : v x = 0) : mapBack (c x).1 = x := by
    have hc : ((c x).1, (0 : ℤ)) = c x := Prod.ext rfl (by simpa [c] using h.symm)
    change c.symm ((c x).1, 0) = x
    rw [hc, c.symm_apply_apply]
  refine {
    toFun := fun x => ⟨(c x.val).1, ?_⟩
    invFun := fun a => ⟨mapBack a.val, ?_, ?_⟩
    left_inv := fun x => Subtype.ext (hc0 x.val x.property.2)
    right_inv := fun a => Subtype.ext (congrArg Prod.fst (c.apply_symm_apply (a.val,0))) }
  · apply (center_mem_iff v z hz K _).1
    change liftZ (mapBack (c x.val).1) ∈ K
    rw [hc0 x.val x.property.2]
    exact x.property.1
  · exact (center_mem_iff v z hz K _).2 a.property
  · change (c (c.symm (a.val, 0))).2 = 0
    rw [c.apply_symm_apply]

#print axioms centerLatticeEquiv
end KoldobskySplit
