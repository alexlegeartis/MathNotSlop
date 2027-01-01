import Graph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem chart (s : Finset E) (l m : E →ₗ[ℝ] ℝ)
    (hl : ∀ x ∈ s, l x = 1) (hm : Set.InjOn m (↑s : Set E))
    {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hne : q ≠ p) :
    ∃ X : ℝ → E, ContDiff ℝ 2 X ∧ (∀ t, l (X t) = 1) ∧
      (∀ t, m (X t) = t) ∧ ∀ x ∈ s, X (m x) = x := by
  classical
  have hd : m q - m p ≠ 0 := sub_ne_zero.mpr (fun h => hne (hm hq hp h))
  let w := (m q - m p)⁻¹ • (q-p)
  have lw : l w = 0 := by simp [w,hl q hq,hl p hp]
  have mw : m w = 1 := by
    simp only [w,map_smul,map_sub,smul_eq_mul,inv_mul_cancel₀ hd]
  let B := fun t : ℝ => p + (t-m p) • w
  have lb (t : ℝ) : l (B t) = 1 := by simp [B,lw,hl p hp]
  have mb (t : ℝ) : m (B t) = t := by simp [B,mw,smul_eq_mul]
  let y := fun x : E => x - B (m x)
  refine ⟨fun t => B t + graph s m y t,?_,?_,?_,?_⟩
  · have db : ContDiff ℝ 2 B := by unfold B; fun_prop
    exact db.add ((graph_smooth s m y).of_le (by decide))
  · intro t
    rw [map_add,lb,graph_kernel s m y l (fun x hx => by simp [y,lb,hl x hx]),add_zero]
  · intro t
    rw [map_add,mb,graph_kernel s m y m (fun x _ => by simp [y,mb]),add_zero]
  · intro x hx
    change B (m x)+graph s m y (m x)=x
    rw [graph_node y hm hx]
    simp [y]
end CW
