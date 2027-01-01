import Criterion
import PowerOrder

namespace HardyDev
noncomputable section
open Set
open scoped BigOperators

/-- Actual internality of the selected root, using every positive
lower/upper bound on the entries. In particular this gives the usual
minimum/maximum defining inequalities for a finite mean. -/
theorem mean_internal (g:Generator){n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x)
    {l u:ℝ}(hl:0<l)(hu:0<u)
    (bounds:∀i,l≤x i ∧ x i≤u):l≤mean g n x ∧ mean g n x≤u :=
  ⟨le_mean_of_nonneg g x hx hl (F_nonneg_at g x hx hl (fun i=>(bounds i).1)),
   mean_le_of_nonpos g x hx hu (F_nonpos_at g x hx hu (fun i=>(bounds i).2))⟩

/-- Exact answer to Páles–Persson Open Problem 1 with the stronger
prescribed Hardy constant. A single explicit earlier published Hardy
criterion is the only external theorem input in this counterexample.
Power-mean ordering, positivity, actual roots, homogeneity, concavity,
integrability and all exponent quantifiers are checked locally. -/
theorem prescribed_counterexample (prior:HardyCriterion){H:ℝ}(hH:1<H):
    ∃g:Generator,
      ConcaveOn ℝ (Ioi 0) g.f ∧
      (∀x:ℝ,0<x→deviation g x x=0) ∧
      (∀x:ℝ,0<x→ContinuousOn (deviation g x) (Ioi 0)) ∧
      (∀x:ℝ,0<x→StrictAntiOn (deviation g x) (Ioi 0)) ∧
      (∀n x,Positive x→0<mean g n x ∧ F g x (mean g n x)=0) ∧
      (∀n x,Positive x→∀a:ℝ,0<a→mean g n (fun i=>a*x i)=a*mean g n x) ∧
      (∀n,ConcaveOn ℝ {x:Fin (n+1)→ℝ | Positive x} (mean g n)) ∧
      HardyConstant (mean g) H ∧
      (∀p:ℝ,p<1→∀C:ℝ,∃n:ℕ,∃x:Fin (n+1)→ℝ,Positive x ∧ C<mean g n x/powerMean p x):=by
  let g:=gen (parameter H) (parameter_pos hH)
  have conc:ConcaveOn ℝ (Ioi 0) g.f:=gen_concave _ _
  have dev:=deviation_properties g
  refine ⟨g,conc,dev.1,dev.2.1,dev.2.2,fun _ x hx=>mean_spec g x hx,
    fun _ x hx _ ha=>mean_homogeneous g x hx ha,
    mean_concave g conc,prescribed_hardy prior hH,?_⟩
  intro p hp C
  obtain ⟨n,x,hx,L⟩:=unbounded_comparison (parameter_pos hH) power_ordering hp C
  exact ⟨n,x,hx,(lt_div_iff₀ (powerMean_pos x hx)).mpr L⟩

/-- The original counterexample theorem plus the general generator lemma
and the already-known sufficiency direction. Two external literature
inputs are kept separate: HardyCriterion is needed for the negative
answer, ClassicalPowerHardy only for the classical positive implication. -/
theorem full_question (prior:HardyCriterion)(classicalHardy:ClassicalPowerHardy):
    (∀H:ℝ,1<H→∃g:Generator,HardyConstant (mean g) H ∧
      (∀p:ℝ,p<1→¬Domination g p)) ∧
    (∀ g : Generator, ∀ r : ℝ, 0 < r → r < 1 → (Domination g r ↔ PowerGrowth g r)) ∧
    (∀ g : Generator, ∀ p : ℝ, p < 1 → Domination g p → ∃ H : ℝ, 0 < H ∧ HardyBound (mean g) H):=by
  refine ⟨?_,fun g _ h1 h2=>power_growth_iff g h1 h2,
    fun g _ hp H=>domination_suffices classicalHardy g hp H⟩
  intro H hH
  exact ⟨gen (parameter H) (parameter_pos hH),prescribed_hardy prior hH,
    fun _ hp=>no_domination (parameter_pos hH) power_ordering hp⟩

end
end HardyDev

#print axioms HardyDev.mean_internal
#print axioms HardyDev.root_exists
#print axioms HardyDev.root_unique
#print axioms HardyDev.mean_homogeneous
#print axioms HardyDev.mean_concave
#print axioms HardyDev.deviation_properties
#print axioms HardyDev.affine_power_bound
#print axioms HardyDev.growth_implies_domination
#print axioms HardyDev.domination_implies_growth
#print axioms HardyDev.power_growth_iff
#print axioms HardyDev.raw_concave
#print axioms HardyDev.raw_inc
#print axioms HardyDev.first_integral
#print axioms HardyDev.second_integral
#print axioms HardyDev.prescribed_integral
#print axioms HardyDev.no_power_growth
#print axioms HardyDev.power_ordering
#print axioms HardyDev.unbounded_comparison
#print axioms HardyDev.power_bound_suffices
#print axioms HardyDev.domination_suffices
#print axioms HardyDev.prescribed_hardy
#print axioms HardyDev.prescribed_counterexample
#print axioms HardyDev.full_question
#check HardyDev.prescribed_counterexample
#check HardyDev.full_question
