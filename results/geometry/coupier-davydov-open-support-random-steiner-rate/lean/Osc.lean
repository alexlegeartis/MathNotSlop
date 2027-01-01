import ArcTarget
open scoped RealInnerProductSpace
namespace Steiner
theorem cap_osc {d : ℕ} (a x : Sphere d) (f : E d → ℝ)
    {θ D : ℝ} (hθ : θ ≤ Real.pi) (hD : 0 ≤ D)
    {m : ℕ} (hm : 0 < m) (hmθ : Real.pi ≤ 2 * (m:ℝ) * θ)
    (hf : ∀ u : Sphere d, Real.cos θ ≤ ⟪(a:E d),(u:E d)⟫ →
      ∀ y : E d, ‖y‖ = 1 → dist (f (reflect u y)) (f y) ≤ D) :
    dist (f x) (f a) ≤ 2 * (m:ℝ) * D := by
  have ha : Real.cos θ ≤ ⟪(a:E d),(a:E d)⟫ := by
    simpa [real_inner_self_eq_norm_sq,a.property] using Real.cos_le_one θ
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  rcases arc_target a x with h|h|⟨b,hb,ho,t,ht,hπ,htx⟩
  · rw [h,dist_self]; positivity
  · rw [h]
    exact (hf a ha a a.property).trans (by nlinarith)
  let s := t/(2*(m:ℝ))
  have hs : 0 ≤ s := by unfold s; positivity
  have hsθ : s ≤ θ := (div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))).mpr (by nlinarith)
  let u : Sphere d := ⟨arcVec a b s,(arc_unit a b hb ho s).1⟩
  have hu : Real.cos θ ≤ ⟪(a:E d),(u:E d)⟫ := by
    rw [show (u:E d) = arcVec a b s from rfl, (arc_unit a b hb ho s).2]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hs hθ hsθ
  let g := fun y : E d => reflect u (reflect a y)
  have aux : ∀ k : ℕ, dist (f (g^[k] a)) (f a) ≤ 2*(k:ℝ)*D := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hy : ‖g^[k] (a:E d)‖ = 1 := by
        unfold g
        rw [arc_word a u b hb ho s rfl k]
        exact (arc_unit a b hb ho _).1
      rw [Function.iterate_succ_apply',Nat.cast_succ]
      have h1 := hf a ha _ hy
      have h2 := hf u hu (reflect a (g^[k] a)) (by rw [LinearIsometryEquiv.norm_map,hy])
      exact (dist_triangle _ (f (reflect a (g^[k] a))) _).trans
        ((add_le_add h2 ((dist_triangle _ (f (g^[k] a)) _).trans (add_le_add h1 ih))).trans (by linarith))
  have he := aux m
  unfold g at he
  rw [arc_word a u b hb ho s rfl m, show (m:ℝ)*(2*s) = t by
    unfold s; field_simp, htx] at he
  exact he
end Steiner
