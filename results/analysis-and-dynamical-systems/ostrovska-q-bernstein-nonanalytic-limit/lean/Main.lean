import Nonanalytic
import Model
open Filter Set
open scoped Topology
noncomputable section
namespace QB

/-- Ostrovska's 2016 question, with the full stronger trace and uniform convergence
claim. The inputs are the bounded Tietze extension theorem and the classical
q-Bernstein partition-of-unity identity, stated independently and precisely. -/
theorem ostrovska2016 (T : TietzeBound) (U : PartitionUnity) (q : ℝ) (hq : 1<q) :
    ∃ (f : ℝ→ℝ) (t : ℕ→ℝ), Continuous f ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ j, t j∈Ioo (0:ℝ) 1) ∧ f 0=0 ∧ (∀ j, f (t j)=Real.sqrt (t j)) ∧
      TendstoUniformlyOn (fun n=>sourceBern q n f) f atTop (Icc 0 1) ∧
      Tendsto (fun j=>f (t j)/t j) atTop atTop ∧
      ¬DifferentiableWithinAt ℝ f (Icc 0 1) 0 ∧
      ¬∃ (R : ℝ) (G : ℂ→ℂ), 0<R ∧ DifferentiableAt ℂ G 0 ∧
        ∀ x∈Icc (0:ℝ) 1, x<R → G (x:ℂ)=(f x:ℂ) := by
  obtain ⟨f,t,hf,ht,ht0,hI,hf0,hft,hU⟩ := witness T U hq
  refine ⟨f,t,hf,ht,ht0,hI,hf0,hft,?_,trace_ratio_diverges ht0 hI hft,trace_nondifferentiable ht0 hI hf0 hft,
    trace_no_complex_extension ht0 hI hf0 hft⟩
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro ε hε
  filter_upwards [hU ε hε,eventually_ge_atTop (1:ℕ)] with n hn hn'
  intro x hx
  rw [sourceBern_eq hq (by omega)]
  exact hn x hx

#print axioms ostrovska2016
#print axioms collision_bound
#print axioms mono_uniform
#print axioms coord_identity
#print axioms weight_poly_approx
#print axioms residual_continuous
#print axioms stage
#print axioms uniform_limit
#print axioms witness
#print axioms sourceBern_eq
#print axioms trace_ratio_diverges
#print axioms trace_no_complex_extension

end QB
