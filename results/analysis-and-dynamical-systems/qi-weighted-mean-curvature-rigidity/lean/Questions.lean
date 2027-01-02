import Weight
import Counter2
import Fn
namespace Qi
open MeasureTheory Set
open scoped Topology ENNReal
theorem first_question :
    ∃ F G : ℝ→ℝ, (∀ t,0<F t ∧ 0<G t) ∧
      (∀ n t,0 < iteratedDeriv n F t) ∧
      (∀ n t,0 < (-1:ℝ)^n*iteratedDeriv n G t) ∧
      ∃ s t : ℝ, s<0 ∧ 0<t ∧ polyN F s<0 ∧ 0<polyN F t ∧ polyN G s<0 ∧ 0<polyN G t := by
  have E (c t:ℝ) : polyN (QiScalar.Fn c 0) t = QiScalar.N c t := by
    unfold polyN QiScalar.N
    simp only [QiScalar.Fn_iter]
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  exact ⟨QiScalar.Fn 1 0,QiScalar.Fn (-1) 0,fun t=>⟨QiScalar.Fn_pos 1 t,QiScalar.Fn_pos (-1) t⟩,
    fun n t=>(QiScalar.Fn_sign n t).1,fun n t=>(QiScalar.Fn_sign n t).2,
    -Real.log 2,Real.log 2,neg_neg_of_pos hl,hl,
    by rw [E]; exact QiScalar.N_sign.2.1,by rw [E]; exact QiScalar.N_sign.1,
    by rw [E]; exact QiScalar.N_sign.2.2.2,by rw [E]; exact QiScalar.N_sign.2.2.1⟩
theorem second_question :
    ∃ f g : ℝ→ℝ, Continuous f ∧ Continuous g ∧
      (∀ u,0<f u ∧ 0<g u) ∧ (∀ u∈Icc (-1) 1,1≤f u ∧ g u<1) ∧
      (¬Pos (Real.log ∘ f) cubeLaw) ∧ (¬Neg (Real.log ∘ f) cubeLaw) ∧
      (¬Pos (Real.log ∘ g) cubeLaw) ∧ (¬Neg (Real.log ∘ g) cubeLaw) := by
  let f := fun u=>Real.exp (2+cube u)
  let g := fun u=>Real.exp (-2+cube u)
  have Ef : Real.log ∘ f = fun u=>2+cube u := by funext u; exact Real.log_exp _
  have Eg : Real.log ∘ g = fun u=>-2+cube u := by funext u; exact Real.log_exp _
  refine ⟨f,g,cube_f_cont 2,cube_f_cont (-2),fun u=>⟨Real.exp_pos _,Real.exp_pos _⟩,
    fun u hu=>⟨cube_f_above hu,cube_f_below hu⟩,?_⟩
  rw [Ef,Eg]
  exact ⟨(cube_wrong 2).1,(cube_wrong 2).2,(cube_wrong (-2)).1,(cube_wrong (-2)).2⟩
lemma unit_weight_eq : weight (fun _=>1) (-1) 1 = cubeLaw := by
  unfold weight cubeLaw intervalLaw
  simp
end Qi
