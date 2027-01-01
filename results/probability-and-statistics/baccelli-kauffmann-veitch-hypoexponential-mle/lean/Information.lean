import Stats
import Direction
open MeasureTheory Set Filter Topology
namespace BKV
noncomputable section
variable (μ : Measure (Sample 1)) [IsProbabilityMeasure μ]
lemma score_moments (hμ : UnitExpLaw μ) {g : ℝ} (hg : 0<g) (hM : ModelFacts μ) (v w : ℝ) :
    Integrable (fun x=>v*scoreR g x+w*scoreH g x) (obsLaw μ (trueTie g)) ∧
    (∫ x,v*scoreR g x+w*scoreH g x ∂obsLaw μ (trueTie g))=0 ∧
    Integrable (fun x=>(v*scoreR g x+w*scoreH g x)^2) (obsLaw μ (trueTie g)) ∧
    (∫ x,(v*scoreR g x+w*scoreH g x)^2 ∂obsLaw μ (trueTie g))=
      2/g^2*v^2-4/g^3*v*w+7/(3*g^4)*w^2 := by
  let a := 2*v/g-w/g^2
  let b := -v
  let c := w/6
  have E1 : (fun x=>v*scoreR g x+w*scoreH g x) =
    (fun x=>a+b*x+c*x^2+0*x^3+0*x^4) := by
    funext x; unfold scoreR scoreH a b c; ring
  have E2 : (fun x=>(v*scoreR g x+w*scoreH g x)^2) =
    (fun x=>a^2+(2*a*b)*x+(b^2+2*a*c)*x^2+(2*b*c)*x^3+c^2*x^4) := by
    funext x; unfold scoreR scoreH a b c; ring
  rw [E1,E2]
  refine ⟨tie_poly_integrable μ hμ hg hM _ _ _ _ _,?_,tie_poly_integrable μ hμ hg hM _ _ _ _ _,?_⟩
  · rw [tie_poly_moment μ hμ hg hM]; unfold a b c
    field_simp [hg.ne'] <;> ring
  · rw [tie_poly_moment μ hμ hg hM]; unfold a b c
    field_simp [hg.ne'] <;> ring
lemma hessian_moment (hμ : UnitExpLaw μ) {g : ℝ} (hg : 0<g) (hM : ModelFacts μ) (v w : ℝ) :
    Integrable (fun x=>D2 g 0 x v w) (obsLaw μ (trueTie g)) ∧
    (∫ x,D2 g 0 x v w ∂obsLaw μ (trueTie g))=
      -(2/g^2*v^2-4/g^3*v*w+7/(3*g^4)*w^2) := by
  have E : (fun x=>D2 g 0 x v w)=
    (fun x=>(-2/g^2*v^2+4/g^3*v*w-w^2/g^4)+0*x+0*x^2+0*x^3+(-w^2/90)*x^4) := by
    funext x; rw [hessian_at_truth hg]; ring
  rw [E]
  refine ⟨tie_poly_integrable μ hμ hg hM _ _ _ _ _,?_⟩
  rw [tie_poly_moment μ hμ hg hM]
  field_simp [hg.ne'] <;> ring
lemma local_bounds {g : ℝ} (hg : 0<g) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ q : ℝ×ℝ, dist q (g,0)<ε → 0≤q.2 →
      0<Q q.1 q.2 ∧ 0<q.1 ∧ ∀ x v w : ℝ, |v|≤1 → |w|≤1 →
      |D1 q.1 q.2 x v w|≤C*(1+x^6) ∧
      |D2 q.1 q.2 x v w|≤C*(1+x^6) ∧ |D3 q.1 q.2 x v w|≤C*(1+x^6) := by
  let d := min (g/2) (g^2/8)
  let Q0 := g^2/8
  let R := 3*g+1
  let C1 := R/Q0+2
  let C2 := 2/Q0+R^2/Q0^2+2
  let C3 := 6*R/Q0^2+2*R^3/Q0^3+6
  let C := C1+C2+C3
  have hQ0 : 0<Q0 := by unfold Q0; positivity
  have hR : 0<R := by unfold R; positivity
  have hC1 : 0<C1 := by unfold C1; positivity
  have hC2 : 0<C2 := by unfold C2; positivity
  have hC3 : 0<C3 := by unfold C3; positivity
  refine ⟨d,C,lt_min (half_pos hg) hQ0,by unfold C; positivity,?_⟩
  intro q hq hh
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hh] at hq
  have hr := abs_lt.mp ((le_max_left _ _).trans_lt hq)
  have hh' := (le_max_right _ _).trans_lt hq
  have hrlo : g/2<q.1 := by linarith [hr.1, min_le_left (g/2) (g^2/8)]
  have hrhi : q.1 < 3*g/2 := by linarith [hr.2,min_le_left (g/2) (g^2/8)]
  have hrpos : 0<q.1 := (half_pos hg).trans hrlo
  have hQ : Q0≤Q q.1 q.2 := by
    unfold Q0 Q
    have H := mul_self_le_mul_self (show 0≤g/2 by positivity) hrlo.le
    have HH := hh'.le.trans (min_le_right (g/2) (g^2/8))
    nlinarith
  refine ⟨hQ0.trans_le hQ,hrpos,?_⟩
  intro x v w hv hw
  have hP : |qprime q.1 v w|≤R := by
    unfold qprime R
    calc
      _ ≤ |2*q.1*v|+|w| := abs_sub _ _
      _ ≤ 3*g+1 := by
        rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hrpos]
        calc
          _ ≤ 2*q.1*1+1 := by gcongr
          _ ≤ _ := by linarith
  obtain ⟨H1,H2,H3⟩ := L_bounds (mul_nonneg hh (sq_nonneg x))
  obtain ⟨B1,B2,B3⟩ := directional_bounds x hQ0 hQ hP hv hw H1 H2 H3
  have E1 : |D1 q.1 q.2 x v w|≤C1*(1+x^6) := by
    unfold D1 C1
    rw [show L1 (q.2*x^2)*(w*x^2)=L1 (q.2*x^2)*w*x^2 by ring]
    exact B1
  have E2 : |D2 q.1 q.2 x v w|≤C2*(1+x^6) := by
    unfold D2 C2
    rw [div_pow,show L2 (q.2*x^2)*(w*x^2)^2=L2 (q.2*x^2)*w^2*x^4 by ring]
    exact B2
  have E3 : |D3 q.1 q.2 x v w|≤C3*(1+x^6) := by
    unfold D3 C3
    rw [show L3 (q.2*x^2)*(w*x^2)^3=L3 (q.2*x^2)*w^3*x^6 by ring]
    exact B3
  refine ⟨E1.trans ?_,E2.trans ?_,E3.trans ?_⟩ <;> apply mul_le_mul_of_nonneg_right _ (by positivity) <;> unfold C <;> linarith
end
end BKV
