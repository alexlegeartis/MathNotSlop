import MarkovModel
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

def block3 (x y z : Bool) : Fin 3→Bool :=
  fun j => if j.val=0 then x else if j.val=1 then y else z

theorem triple_mass {δ : ℝ} {μ : Measure SignSeq} (h : MarkovSpec δ μ)
    (x y z : Bool) :
    μ.real {w | w (-1)=x ∧ w 0=y ∧ w 1=z} =
      (1/2:ℝ)*transStep δ x y*transStep δ y z := by
  have H := h.blocks (-1) 2 (block3 x y z)
  have he : {w : SignSeq | ∀ j : Fin 3, w (-1+(j.val:ℤ))=block3 x y z j} =
      {w | w (-1)=x ∧ w 0=y ∧ w 1=z} := by
    ext w
    constructor
    · intro hw
      change ∀ j : Fin 3, w (-1+(j.val:ℤ))=block3 x y z j at hw
      exact ⟨by simpa [block3] using hw 0,by simpa [block3] using hw 1,by simpa [block3] using hw 2⟩
    · intro hw
      change w (-1)=x ∧ w 0=y ∧ w 1=z at hw
      intro j
      fin_cases j
      · simpa [block3] using hw.1
      · simpa [block3] using hw.2.1
      · simpa [block3] using hw.2.2
  rw [he] at H
  rw [H]
  simp [Fin.prod_univ_succ,block3,mul_assoc]

def tripleEval (w : SignSeq) : Bool×Bool×Bool := (w (-1),w 0,w 1)

theorem tripleEval_measurable : Measurable tripleEval :=
  (measurable_pi_apply (-1:ℤ)).prodMk ((measurable_pi_apply (0:ℤ)).prodMk (measurable_pi_apply (1:ℤ)))

def threeSignal (a b : ℝ) (x : Bool×Bool×Bool) : ℝ :=
  a*sign x.1+b*sign x.2.1+a*sign x.2.2

/-- Finite triple law derived from the exact consecutive-cylinder law. -/
theorem triple_expectation {δ : ℝ} {μ : Measure SignSeq} (h : MarkovSpec δ μ)
    (f : Bool×Bool×Bool→ℝ) :
    (∫ w, f (tripleEval w) ∂μ)=
      ∑ xyz : Bool×Bool×Bool, ((1/2:ℝ)*transStep δ xyz.1 xyz.2.1*
        transStep δ xyz.2.1 xyz.2.2)*f xyz := by
  letI : IsProbabilityMeasure μ := h.probability
  rw [integral_finite_push μ tripleEval tripleEval_measurable f]
  apply sum_congr rfl
  intro xyz _
  have he : tripleEval ⁻¹' {xyz}={w | w (-1)=xyz.1 ∧ w 0=xyz.2.1 ∧ w 1=xyz.2.2} := by
    ext w; simp [tripleEval,Prod.ext_iff]
  rw [he,triple_mass h]

/-- Exact first and second moments of the normalized polymer's finite sign combination. -/
theorem markov_linear_mean {δ : ℝ} {μ : Measure SignSeq} (h : MarkovSpec δ μ) (a b c : ℝ) :
    (∫ w, (1+c*threeSignal a b (tripleEval w)) ∂μ)=1 := by
  rw [triple_expectation h (fun xyz => 1+c*threeSignal a b xyz)]
  simp [Fintype.sum_prod_type,Fintype.sum_bool,transStep,threeSignal,sign]
  ring

theorem markov_quadratic_mean {δ : ℝ} {μ : Measure SignSeq} (h : MarkovSpec δ μ) (a b c : ℝ) :
    (∫ w, (1+c*threeSignal a b (tripleEval w))^2 ∂μ)=
      1+c^2*(2*a^2+b^2+4*a*b*(2*δ-1)+2*a^2*(2*δ-1)^2) := by
  rw [triple_expectation h (fun xyz => (1+c*threeSignal a b xyz)^2)]
  simp [Fintype.sum_prod_type,Fintype.sum_bool,transStep,threeSignal,sign]
  ring

theorem variance_gap (ρ : ℝ) :
    (2*(3/10:ℝ)^2+(2/5)^2+4*(3/10)*(2/5)*ρ+2*(3/10)^2*ρ^2) -
    (2*(1/4:ℝ)^2+(1/2)^2+4*(1/4)*(1/2)*ρ+2*(1/4)^2*ρ^2)
      =(ρ-1)*(11*ρ+7)/200 := by ring

theorem markov_gap_positive {δ c : ℝ} (hd : δ<2/11) (hc : 0<c) :
    0<c^2*((2*δ-1)-1)*(11*(2*δ-1)+7)/200 := by
  have hA : 2*δ-1-1<0 := by linarith
  have hB : 11*(2*δ-1)+7<0 := by linarith
  have H := mul_pos_of_neg_of_neg hA hB
  have H' := mul_pos (pow_pos hc 2) H
  rw [mul_assoc]
  exact div_pos H' (by norm_num)

end
end Junk

