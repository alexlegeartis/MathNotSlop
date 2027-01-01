import Normalize
open scoped ENNReal BigOperators
open Set Filter Topology Finset MeasureTheory
namespace KMW
noncomputable section

/-- Quantitative classical Bernstein theorem for absolutely convergent Fourier series,
    specialized to holomorphic functions with zero constant coefficient. The norm
    estimate follows by the usual dyadic Parseval argument for exponent β>1/2. -/
def BernsteinInput : Prop := ∃ J : ℝ,0<J ∧ ∀ (f : ℂ→ℂ) (C : ℝ),
  0≤C → f 0=0 → DifferentiableOn ℂ f odisk → HB f C →
  ∃ b : Coeff,(∀ z∈disk,value b z=f z) ∧ ‖b‖≤J*C

def trunc (b : Coeff) (N : ℕ) : Coeff := ∑ n∈range N,lp.single 1 n (b n)
def pol (b : Coeff) (N : ℕ) (z : ℂ) : ℂ := ∑ n∈range N,b n*z^(n+1)
lemma trunc_apply (b : Coeff) (N n : ℕ) : trunc b N n=if n<N then b n else 0 := by
  classical
  unfold trunc
  rw [lp.coeFn_sum,Finset.sum_apply]
  simp [lp.single_apply,Pi.single_apply,Finset.sum_ite_eq',Finset.mem_range,eq_comm]
lemma trunc_tendsto (b : Coeff) : Tendsto (trunc b) atTop (𝓝 b) := by
  exact (lp.hasSum_single (p:=1) (by simp) b).tendsto_sum_nat
lemma value_summable (b : Coeff) {z : ℂ} (hz : z∈disk) : Summable (fun n=>b n*z^(n+1)) :=
  pair_summable b (moment z hz)
lemma value_add (b q : Coeff) {z : ℂ} (hz : z∈disk) : value (b+q) z=value b z+value q z := by
  unfold value
  simp only [lp.coeFn_add,Pi.add_apply,add_mul]
  exact (value_summable b hz).tsum_add (value_summable q hz)
lemma trunc_value (b : Coeff) (N : ℕ) {z : ℂ} (hz : z∈disk) :
    value (trunc b N) z=pol b N z := by
  unfold value pol
  rw [tsum_eq_sum (s:=range N) (fun n hn=>by rw [trunc_apply,if_neg (by simpa using hn),zero_mul])]
  apply Finset.sum_congr rfl
  intro n hn
  rw [trunc_apply,if_pos (Finset.mem_range.mp hn)]
lemma pol_zero (b : Coeff) (N : ℕ) : pol b N 0=0 := by simp [pol]
lemma pol_analytic (b : Coeff) (N : ℕ) : Differentiable ℂ (pol b N) := by
  unfold pol
  exact Differentiable.fun_sum (fun n _=> (differentiable_const _).mul (differentiable_id.pow _))

/-- Classical maximum modulus on the disk for a nonzero polynomial. The
    coefficient nonvanishing hypothesis is just polynomial nontriviality. -/
def PolynomialPeakInput : Prop := ∀ (b : Coeff) (N : ℕ), trunc b N≠0 →
  ∃ u : Circ, 0<‖pol b N (u:ℂ)‖ ∧ ∀ z∈disk,‖pol b N z‖≤‖pol b N (u:ℂ)‖

lemma trunc_nonzero_approx (b : Coeff) {ε : ℝ} (hε : 0<ε) :
    ∃ (q : Coeff) (N : ℕ), trunc q N≠0 ∧ ‖trunc q N-b‖<ε := by
  classical
  by_cases hb : b=0
  · subst b
    let q : Coeff := lp.single 1 0 (↑(ε/2):ℂ)
    have hq : q≠0 := by
      intro he
      have h := congrArg (fun r : Coeff=>r 0) he
      simp [q] at h
      linarith
    have H : trunc q 1=q := by
      ext n
      simp [trunc,q]
    refine ⟨q,1,by simpa only [H] using hq,?_⟩
    rw [H,sub_zero,lp.norm_single (by norm_num : (0:ENNReal)<1),Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  · have H := (Metric.tendsto_nhds.mp (trunc_tendsto b)) (min ε ‖b‖) (lt_min hε (norm_pos_iff.mpr hb))
    obtain ⟨N,hN⟩ := eventually_atTop.mp H
    have hh := hN N le_rfl
    rw [dist_eq_norm] at hh
    refine ⟨b,N,?_,lt_of_lt_of_le hh (min_le_left _ _)⟩
    intro he
    rw [he,zero_sub,norm_neg] at hh
    exact (not_lt_of_ge (min_le_right _ _)) hh

/-- Full series representation of the normalized Schur peak map. -/
theorem G_coeff {δ L : ℝ} (D : RegularMeasure δ L) (hδ : 0<δ) (hδ1 : δ≤1) (hL : 0<L)
    (priorA : CauchyAnalyticInput) {J : ℝ} (hJ : ∀ (f : ℂ→ℂ) (C : ℝ),
  0≤C → f 0=0 → DifferentiableOn ℂ f odisk → HB f C →
  ∃ b : Coeff,(∀ z∈disk,value b z=f z) ∧ ‖b‖≤J*C) :
  ∃ b : Coeff,(∀ z∈disk,value b z=G D z) ∧ ‖b-lp.single 1 0 1‖≤J*(C1 L*c δ) := by
  obtain ⟨q,hq,hqn⟩ := hJ (fun z=>G D z-z) (C1 L*c δ) (by positivity [C1_pos hL,cpos hδ])
    (by rw [G_zero D hδ hδ1,sub_zero]) ((G_analytic D hδ hδ1 priorA).sub differentiableOn_id)
    (G_small D hδ hδ1 hL)
  refine ⟨lp.single 1 0 1+q,?_,?_⟩
  · intro z hz
    rw [value_add _ _ hz,hq z hz]
    have he : value (lp.single 1 0 (1:ℂ)) z=z := by
      unfold value
      rw [tsum_eq_single 0 (fun n hn=>by rw [lp.single_apply_ne 1 0 1 hn,zero_mul])]
      simp
    rw [he]; ring
  · simpa using hqn

theorem near_identity (priorC : CantorInput) (priorA : CauchyAnalyticInput) (priorB : BernsteinInput)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (b : Coeff) (μ : Measure Circ) (hμ : IsProbabilityMeasure μ),
      ‖b-lp.single 1 0 1‖<ε ∧ Rajchman μ ∧ (∀ z∈disk,‖value b z‖≤1) ∧
      (∀ᵐ u : Circ ∂μ,value b (u:ℂ)=1) := by
  obtain ⟨L,hL,hCantor⟩ := priorC
  obtain ⟨J,hJ,hBern⟩ := priorB
  have hp : 0<J*C1 L := mul_pos hJ (C1_pos hL)
  let δ := min (1/10) ((ε/(2*(J*C1 L)))^(1/α))
  have hdpos : 0<δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hd10 : δ≤1/10 := min_le_left _ _
  have hd1 : δ≤1 := hd10.trans (by norm_num)
  have hsmall : J*(C1 L*c δ)<ε := by
    have H := Real.rpow_le_rpow hdpos.le (min_le_right (1/10) ((ε/(2*(J*C1 L)))^(1/α))) αpos.le
    rw [←Real.rpow_mul (by positivity : 0≤ε/(2*(J*C1 L))),show (1/α)*α=1 by norm_num [α],Real.rpow_one] at H
    have HH := mul_le_mul_of_nonneg_left H hp.le
    have he : J*C1 L*(ε/(2*(J*C1 L)))=ε/2 := by field_simp [hp.ne',hJ.ne',(C1_pos hL).ne']
    rw [he] at HH
    unfold c
    nlinarith
  obtain ⟨D⟩ := hCantor δ hdpos hd10
  obtain ⟨b,hb,hbn⟩ := G_coeff D hdpos hd1 hL priorA hBern
  refine ⟨b,D.μ,D.prob,hbn.trans_lt hsmall,D.raj,?_,?_⟩
  · intro z hz; rw [hb z hz]; exact G_disk D hdpos hd1 hz
  · filter_upwards [D.support] with u hu
    rw [hb _ (by rw [disk,mem_setOf_eq,circ_norm]),G_peak D hdpos hd1 hu]
end
end KMW
