import ProcessModel

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Branching
universe u
variable {Ω:Type u} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {A:Offspring}

lemma rowSet_measurable (I:IIDArray A Ω μ) (n k:ℕ) (x:Row k):
    MeasurableSet (rowSet I.X n k x):=
  (future_ambient I.X I.measurable_X n) _ (rowSet_future I.X n k x)

/-- From the literal finite row probabilities and ordinary independent
future-row factorization, derive the finite weighted branching path
expectation recurrence inside Lean. This is not an assumed branching
process Markov or reward theorem. -/
theorem path_integral (I:IIDArray A Ω μ) (F:∀ k,Row k→E) (T n z:ℕ):
    (∫⁻ ω,pathProduct I.X F T n z ω ∂μ)=iterateK (weightKernel A F) (const 1) T z:=by
  induction T generalizing n z with
  | zero => simp [pathProduct,iterateK,const]
  | succ T ih =>
    classical
    simp only [iterateK]
    rw [show pathProduct I.X F (T+1) n z=(fun ω=>∑' x:Row z,
      (rowSet I.X n z x).indicator (fun ω=>F z x*pathProduct I.X F T (n+1) (pop x) ω) ω)
      from funext (path_expand I.X F T n z)]
    have hm:∀ x:Row z,Measurable ((rowSet I.X n z x).indicator
        (fun ω=>F z x*pathProduct I.X F T (n+1) (pop x) ω)):=by
      intro x
      exact (measurable_const.mul (path_ambient_measurable I.X I.measurable_X F T (n+1) (pop x))).indicator
        (rowSet_measurable I n z x)
    rw [lintegral_tsum (fun x=>(hm x).aemeasurable),weightKernel_eval]
    unfold rowExpect
    apply tsum_congr
    intro x
    rw [lintegral_indicator (rowSet_measurable I n z x),
      lintegral_const_mul _ (path_ambient_measurable I.X I.measurable_X F T (n+1) (pop x)),
      I.row_factor n z x _ (path_measurable I.X F T (n+1) (pop x)),
      ih (n+1) (pop x)]
    change F z x*(rowMass A z x*iterateK (weightKernel A F) (const 1) T (pop x))=
      rowMass A z x*(F z x*iterateK (weightKernel A F) (const 1) T (pop x))
    ac_rfl

def expFactor (A:Offspring) (ε:ℝ) (t:E) (k:ℕ) (x:Row k):E:=
  1+t*ind (BadRow A ε k) x

lemma exp_weight_kernel (A:Offspring) (ε:ℝ) (t:E):
    weightKernel A (expFactor A ε t)=expK (stepKernel A) (markKernel A ε) t:=by
  classical
  funext k l
  unfold weightKernel expK stepKernel markKernel rowKernel rowProb expFactor
  have he:(fun x:Row k=>ind (fun x=>pop x=l) x*(1+t*ind (BadRow A ε k) x))=
    (fun x=>ind (fun x=>pop x=l ∧ True) x+t*ind (fun x=>pop x=l ∧ BadRow A ε k x) x):=by
    funext x
    by_cases hp:pop x=l <;> by_cases hb:BadRow A ε k x <;> simp [ind,hp,hb]
  rw [he,rowExpect_add]
  unfold rowExpect
  rw [←ENNReal.tsum_mul_left]
  congr 1; apply tsum_congr; intro x
  change rowMass A k x*(t*ind (fun x=>pop x=l ∧ BadRow A ε k x) x)=_
  ac_rfl

def growthFactor (r:ℝ) (k:ℕ) (x:Row k):E:=ind (Good r k) (pop x)

lemma growth_weight_kernel (A:Offspring) (r:ℝ):
    weightKernel A (growthFactor r)=goodK (stepKernel A) r:=by
  classical
  funext k l
  unfold weightKernel growthFactor goodK restrictK stepKernel rowKernel rowProb rowExpect
  rw [←ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  by_cases h:pop x=l
  · simp [ind,h]
  · simp [ind,h]

theorem path_exp_integral (I:IIDArray A Ω μ) (ε:ℝ) (t:E) (T n z:ℕ):
    (∫⁻ ω,pathProduct I.X (expFactor A ε t) T n z ω ∂μ)=
      expIter (stepKernel A) (markKernel A ε) t T z:=by
  rw [path_integral I,exp_weight_kernel]
  rfl

theorem path_growth_integral (I:IIDArray A Ω μ) (r:ℝ) (T n z:ℕ):
    (∫⁻ ω,pathProduct I.X (growthFactor r) T n z ω ∂μ)=grow (stepKernel A) r T z:=by
  rw [path_integral I,growth_weight_kernel]
  rfl

#print axioms path_integral
#print axioms path_exp_integral
#print axioms path_growth_integral
end Branching
