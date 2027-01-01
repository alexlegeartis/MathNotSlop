import RenormMain
open Set Metric
open scoped ContDiff
namespace BG
noncomputable section

def LocalContinuousDC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E→ℝ) (x : E) : Prop :=
  ∃ r : ℝ, 0<r ∧ ∃ f g : E→ℝ,
    ContinuousOn f (ball x r) ∧ ContinuousOn g (ball x r) ∧
    ConvexOn ℝ (ball x r) f ∧ ConvexOn ℝ (ball x r) g ∧
    ∀ y∈ball x r, F y=f y-g y

/-- Scalar C²-on-an-open-interval specialization of the established local
    DC composition theorem of Veselý--Zajíček, cited by Bačák--Borwein
    (2011) Theorem 2.7 (manuscript p.5), with continuous convex inputs. -/
def ScalarCompositionInput : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set E) (f g : E→ℝ) (φ : ℝ→ℝ),
    IsOpen A → Convex ℝ A →
    ContinuousOn f A → ContinuousOn g A → ConvexOn ℝ A f → ConvexOn ℝ A g →
    (∀ y∈A, 0<f y-g y) → ContDiffOn ℝ 2 φ (Ioi 0) →
    ∀ x∈A, LocalContinuousDC (fun y=>φ (f y-g y)) x

theorem hilbert_positive (prior : ScalarCompositionInput)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (hC : IsClosed C) (hne : C.Nonempty)
    {x : E} (hx : x∉C) {α : ℝ} (ha : 0<α) :
    LocalContinuousDC (fun y : E => (infDist y C)^α) x := by
  let r := infDist x C/2
  have hd : 0 < infDist x C := (hC.notMem_iff_infDist_pos hne).1 hx
  have hr : 0<r := by unfold r; positivity
  let f : E→ℝ := fun y=>‖y‖^2
  let g : E→ℝ := support C
  have he (y : E) : f y-g y=(infDist y C)^2 := by unfold f g support sqdist; ring
  have hg : Continuous g := by
    unfold g support sqdist
    exact (continuous_norm.pow 2).sub ((continuous_infDist_pt C).pow 2)
  have hc : ContDiffOn ℝ 2 (fun t : ℝ=>t^(α/2)) (Ioi 0) := by
    intro t ht
    exact (contDiffAt_id.rpow_const_of_ne (mem_Ioi.mp ht).ne').contDiffWithinAt
  have hpos : ∀ y∈ball x r, 0<f y-g y := by
    intro y hy
    rw [he]
    have hi := infDist_le_infDist_add_dist (s:=C) (x:=x) (y:=y)
    rw [dist_comm] at hi
    have hyy := mem_ball.mp hy
    unfold r at hyy
    have hp : 0 < infDist y C := by linarith
    positivity
  have h := prior E (ball x r) f g (fun t=>t^(α/2)) isOpen_ball (convex_ball _ _)
    ((continuous_norm.pow 2).continuousOn) hg.continuousOn
    (sqnorm_convex.subset (subset_univ _) (convex_ball _ _))
    ((support_convex C hne).subset (subset_univ _) (convex_ball _ _))
    hpos hc x (mem_ball_self hr)
  have hF : (fun y : E => (f y-g y)^(α/2))=(fun y : E => (infDist y C)^α) := by
    funext y
    rw [he,←Real.rpow_natCast,←Real.rpow_mul infDist_nonneg]
    norm_num only [Nat.cast_ofNat]; rw [show (2:ℝ)*(α/2)=α by ring]
  exact hF ▸ h

end
end BG
