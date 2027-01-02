import Coin
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal
namespace CMVW
lemma cond_coin (n : ℕ) (i : Fin 4) :
    μ[((fun ω : Ω => ω n) ⁻¹' {i}).indicator (1 : Ω → ℝ) | F n] =ᵐ[μ]
      fun _ => (1/4:ℝ) := by
  have hs := (eval_meas n) (measurableSet_singleton i)
  have hms : MeasurableSet[MeasurableSpace.comap (fun ω : Ω => ω n) inferInstance]
      ((fun ω : Ω => ω n) ⁻¹' {i}) := ⟨{i},measurableSet_singleton i,rfl⟩
  have hx : StronglyMeasurable[MeasurableSpace.comap (fun ω : Ω => ω n) inferInstance]
      (((fun ω : Ω => ω n) ⁻¹' {i}).indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator hms
  have t := condExp_indep_eq (eval_meas n).comap_le (F.le n) hx (prefix_ind n)
  have prob : μ ((fun ω : Ω => ω n) ⁻¹' {i}) = 1/4 := by
    rw [← Measure.map_apply (eval_meas n) (measurableSet_singleton i),eval_law,ν_singleton]
  simp only [integral_indicator_one hs,measureReal_def,prob] at t
  norm_num at t
  exact t

lemma cond_step (n : ℕ) (f : Fin 4 → Ω → ℝ)
    (hf : ∀ i, StronglyMeasurable[F n] (f i)) (hi : ∀ i, Integrable (f i) μ) :
    μ[(fun ω => f (ω n) ω) | F n] =ᵐ[μ] fun ω => avg (fun i => f i ω) := by
  let g : Ω → Fin 4 := fun ω => ω n
  let S := fun i : Fin 4 => g ⁻¹' {i}
  have sm (i : Fin 4) : MeasurableSet (S i) := (eval_meas n) (measurableSet_singleton i)
  let X := fun i => (S i).indicator (1 : Ω → ℝ)
  let Y := fun i => f i * X i
  have eq (i : Fin 4) : Y i = (S i).indicator (f i) := by
    funext ω
    by_cases h : ω ∈ S i <;> simp [Y,X,h]
  have yi (i : Fin 4) : Integrable (Y i) μ := by rw [eq]; exact (hi i).indicator (sm i)
  have xi (i : Fin 4) : Integrable (X i) μ := (integrable_const (1:ℝ)).indicator (sm i)
  have c (i : Fin 4) : μ[Y i | F n] =ᵐ[μ] fun ω => f i ω * (1/4:ℝ) := by
    refine (condExp_mul_of_stronglyMeasurable_left (f:=f i) (g:=X i) (hf i) (yi i) (xi i)).trans ?_
    have e : μ[X i | F n] =ᵐ[μ] fun _ => (1/4:ℝ) := cond_coin n i
    filter_upwards [e] with ω hω
    simp only [Pi.mul_apply,hω]
  have all : (fun ω : Ω => f (ω n) ω) = ∑ i, Y i := by
    funext ω
    rw [Finset.sum_apply]
    simp only [eq]; simp [Set.indicator,S,g]
  rw [all]
  refine (condExp_finsetSum (s:=univ) (f:=Y) (fun i _ => yi i) (F n)).trans ?_
  filter_upwards [ae_all_iff.mpr c] with ω hω
  rw [Finset.sum_apply]
  simp only [hω,avg,← sum_mul]
  ring
end CMVW
