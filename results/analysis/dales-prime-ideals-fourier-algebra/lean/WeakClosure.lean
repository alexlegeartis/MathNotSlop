import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
open Set Metric
namespace WeakClosure
theorem compact_coeff {E Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Γ → E) {C : ℝ} (hC : 0 ≤ C) :
    IsCompact {a : Γ → ℂ | ∃ L : E →L[ℂ] ℂ, ‖L‖ ≤ C ∧ ∀ i, a i = L (f i)} := by
  let B : Set (E → ℂ) := {u | ∀ x, u x ∈ closedBall (0:ℂ) (C * ‖x‖)}
  have hb : IsCompact B := isCompact_pi_infinite
    (s := fun x : E => closedBall (0:ℂ) (C * ‖x‖)) (fun _ => isCompact_closedBall _ _)
  let A : Set (E → ℂ) := ⋂ x : E, ⋂ y : E, {u | u (x+y) = u x + u y}
  let S : Set (E → ℂ) := ⋂ r : ℂ, ⋂ x : E, {u | u (r • x) = r • u x}
  have ha : IsClosed A := isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  have hs : IsClosed S := isClosed_iInter fun r => isClosed_iInter fun x =>
    isClosed_eq (continuous_apply _) ((continuous_const : Continuous (fun _ : E → ℂ => r)).smul (continuous_apply x))
  let p : (E → ℂ) → Γ → ℂ := fun u i => u (f i)
  have hc : Continuous p := continuous_pi fun i => continuous_apply (f i)
  suffices he : {a : Γ → ℂ | ∃ L : E →L[ℂ] ℂ, ‖L‖ ≤ C ∧ ∀ i, a i = L (f i)} = p '' (B ∩ (A ∩ S)) by
    rw [he]; exact (hb.inter_right (ha.inter hs)).image hc
  apply Set.ext; intro a
  constructor
  · rintro ⟨L,hL,h⟩
    refine ⟨(fun x => L x), ⟨?_,?_,?_⟩, funext fun i => (h i).symm⟩
    · intro x
      rw [mem_closedBall, dist_zero_right]
      exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg x))
    · exact mem_iInter.mpr fun x => mem_iInter.mpr fun y => map_add L x y
    · exact mem_iInter.mpr fun r => mem_iInter.mpr fun x => map_smul L r x
  · rintro ⟨u,⟨hu,huA,huS⟩,rfl⟩
    let l : E →ₗ[ℂ] ℂ := {
      toFun := u
      map_add' := fun x y => mem_iInter.mp (mem_iInter.mp huA x) y
      map_smul' := fun r x => by
        change u (r • x) = r • u x
        exact mem_iInter.mp (mem_iInter.mp huS r) x }
    have hl : ∀ x, ‖l x‖ ≤ C * ‖x‖ := by
      intro x
      change ‖u x‖ ≤ C * ‖x‖
      simpa only [mem_closedBall, dist_zero_right] using hu x
    exact ⟨l.mkContinuous C hl, l.mkContinuous_norm_le hC hl, fun _ => rfl⟩
end WeakClosure
