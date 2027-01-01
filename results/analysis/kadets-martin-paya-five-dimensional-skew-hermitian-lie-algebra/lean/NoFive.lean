import RankBase
import Bridge
import Mathlib.Tactic.FinCases
namespace KMP
open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius
noncomputable section
/-- The three orthonormal commuting directions forced by a compact
five-dimensional Lie algebra cannot occur among skew five-by-five matrices. -/
theorem no_five_matrix (rot:RotationInput) (L:Submodule ℝ (Mat 5)) (h:SkewClosed L) :
    Module.finrank ℝ L≠5 := by
  intro hd
  let B:=bracket L h
  have hf : Module.finrank ℝ (flSub L)=5 := (finrank_flSub L).trans hd
  obtain ⟨b,h03,h04,h34⟩ := B.commutingFrame hf
  let idx : Fin 3→Fin 5 := ![0,3,4]
  have hi : Function.Injective idx := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [idx] at h ⊢
  let v : Fin 3→flSub L := b ∘ idx
  have hv : Orthonormal ℝ v := b.orthonormal.comp idx hi
  let A : Fin 3→Mat 5 := mat L ∘ v
  have ha : LinearIndependent ℝ A := hv.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (mat_inj L))
  have hs : ∀ i, (A i)ᵀ = -A i := fun i=>h.skew _ (mat_mem L _)
  have hc : ∀ i j, A i*A j=A j*A i := by
    intro i j
    apply sub_eq_zero.mp
    change comm (mat L (v i)) (mat L (v j))=0
    rw [← bracket_apply L h]
    change mat L (B.br (v i) (v j))=0
    have H : B.br (v i) (v j)=0 := by
      fin_cases i <;> fin_cases j <;> simp [v,idx,B.alt,h03,h04,h34]
      all_goals first
        | rw [B.antisymm, h03,neg_zero]
        | rw [B.antisymm, h04,neg_zero]
        | rw [B.antisymm, h34,neg_zero]
    rw [H,map_zero]
  have impossible := commuting_rank rot A hs hc ha
  omega
end
end KMP
