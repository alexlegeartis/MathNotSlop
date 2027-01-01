import TwoStage
import Derivatives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Sqrt
open Set Filter Topology MeasureTheory
namespace BKV
noncomputable section
lemma A_sinh_mul (s : ℝ) : s*A 0 (s^2)=Real.sinh s := by
  rw [A,←tsum_mul_left,Real.sinh_eq_tsum]
  apply tsum_congr
  intro n
  have hc : c 0 n=1/((2*n+1).factorial:ℝ) := by
    unfold c
    simp only [Nat.add_zero]
    field_simp
  rw [hc,←pow_mul,pow_succ]
  ring
def localDomain : Set (ℝ×ℝ) := {q | 0<q.1 ∧ 0≤q.2 ∧ q.2<q.1^2}
def fromLocal (q : ℝ×ℝ) : Param 1 := (q.1-Real.sqrt q.2,fun _ => 1/(q.1+Real.sqrt q.2))
def toLocal (p : Param 1) : ℝ×ℝ :=
  ((p.1+(p.2 0)⁻¹)/2,(((p.2 0)⁻¹-p.1)/2)^2)
lemma fromLocal_finite {q : ℝ×ℝ} (hq : q∈localDomain) : FiniteRates (fromLocal q) := by
  have hr := hq.1
  have hh := hq.2.1
  have hs : Real.sqrt q.2<q.1 := (Real.sqrt_lt hh hr.le).2 hq.2.2
  have hB : 0<q.1+Real.sqrt q.2 := add_pos_of_pos_of_nonneg hr (Real.sqrt_nonneg _)
  have ha : 0<q.1-Real.sqrt q.2 := sub_pos.mpr hs
  have hAB : q.1-Real.sqrt q.2≤q.1+Real.sqrt q.2 := by linarith [Real.sqrt_nonneg q.2]
  refine ⟨⟨ha,fun i j _ => le_rfl,fun _ => ⟨(one_div_pos.mpr hB).le,?_⟩⟩,fun _ => one_div_pos.mpr hB⟩
  change (q.1-Real.sqrt q.2)*(1/(q.1+Real.sqrt q.2))≤1
  rw [mul_one_div,div_le_one hB]
  exact hAB
lemma slow_le_fast {p : Param 1} (hp : FiniteRates p) : p.1≤(p.2 0)⁻¹ := by
  rw [←one_div,le_div_iff₀ (hp.2 0)]
  exact (hp.1.2.2 0).2
lemma toLocal_valid {p : Param 1} (hp : FiniteRates p) : toLocal p∈localDomain := by
  have hb : 0<(p.2 0)⁻¹ := inv_pos.mpr (hp.2 0)
  have ha := hp.1.1
  refine ⟨by unfold toLocal; positivity,by unfold toLocal; positivity,?_⟩
  change (((p.2 0)⁻¹-p.1)/2)^2<((p.1+(p.2 0)⁻¹)/2)^2
  nlinarith only [mul_pos ha hb]
lemma local_inverse {p : Param 1} (hp : FiniteRates p) : fromLocal (toLocal p)=p := by
  have he : Real.sqrt ((((p.2 0)⁻¹-p.1)/2)^2)=((p.2 0)⁻¹-p.1)/2 :=
    Real.sqrt_sq (div_nonneg (sub_nonneg.mpr (slow_le_fast hp)) (by norm_num))
  apply Prod.ext
  · change (p.1+(p.2 0)⁻¹)/2-Real.sqrt ((((p.2 0)⁻¹-p.1)/2)^2)=p.1
    rw [he]; ring
  · funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    change 1/((p.1+(p.2 0)⁻¹)/2+Real.sqrt ((((p.2 0)⁻¹-p.1)/2)^2))=p.2 0
    rw [he,show (p.1+(p.2 0)⁻¹)/2+((p.2 0)⁻¹-p.1)/2=(p.2 0)⁻¹ by ring,one_div,inv_inv]
lemma toLocal_cont {p : Param 1} (hp : FiniteRates p) : ContinuousAt toLocal p := by
  have H : ContinuousAt (fun p : Param 1 => (p.2 0)⁻¹) p :=
    ((continuous_apply (0:Fin 1)).comp continuous_snd).continuousAt.inv₀ (hp.2 0).ne'
  unfold toLocal
  exact ((continuous_fst.continuousAt.add H).div_const 2).prodMk
    (((H.sub continuous_fst.continuousAt).div_const 2).pow 2)
lemma local_gap {p : Param 1} (hp : FiniteRates p) :
    rates p 1-rates p 0=2*Real.sqrt (toLocal p).2 := by
  change (p.2 0)⁻¹-p.1=2*Real.sqrt ((((p.2 0)⁻¹-p.1)/2)^2)
  rw [Real.sqrt_sq (div_nonneg (sub_nonneg.mpr (slow_le_fast hp)) (by norm_num))]
  ring
variable (μ : Measure (Sample 1)) [IsProbabilityMeasure μ]
lemma density_local (hμ : UnitExpLaw μ) {r h x : ℝ} (hq : (r,h)∈localDomain) (hx : 0<x) :
    density μ (fromLocal (r,h)) x=Q r h*x*Real.exp (-r*x)*A 0 (h*x^2) := by
  have hs : Real.sqrt h<r := (Real.sqrt_lt hq.2.1 hq.1.le).2 hq.2.2
  have ha := sub_pos.mpr hs
  have hAB : r-Real.sqrt h≤r+Real.sqrt h := by linarith [Real.sqrt_nonneg h]
  rw [fromLocal,density_two hμ ha hAB hx]
  by_cases hh : h=0
  · subst h
    simp [Real.sqrt_zero, Q,A_initial.1] <;> ring <;> simp
  · have hs' : 0<Real.sqrt h := Real.sqrt_pos.mpr (lt_of_le_of_ne hq.2.1 (Ne.symm hh))
    have hne : r-Real.sqrt h≠r+Real.sqrt h := by linarith
    rw [if_neg hne]
    have hsq : (Real.sqrt h*x)^2=h*x^2 := by rw [mul_pow,Real.sq_sqrt hq.2.1]
    have hS := A_sinh_mul (Real.sqrt h*x)
    rw [hsq,Real.sinh_eq] at hS
    have hE1 : Real.exp (-(r-Real.sqrt h)*x)=Real.exp (-r*x)*Real.exp (Real.sqrt h*x) := by
      rw [←Real.exp_add]; congr 1 <;> ring
    have hE2 : Real.exp (-(r+Real.sqrt h)*x)=Real.exp (-r*x)*Real.exp (-(Real.sqrt h*x)) := by
      rw [←Real.exp_add]; congr 1 <;> ring
    rw [hE1,hE2,show (r+Real.sqrt h)-(r-Real.sqrt h)=2*Real.sqrt h by ring,
      show (r-Real.sqrt h)*(r+Real.sqrt h)=Q r h by unfold Q; nlinarith [Real.sq_sqrt hq.2.1]]
    have hdiff : Real.exp (Real.sqrt h*x)-Real.exp (-(Real.sqrt h*x))=
        2*(Real.sqrt h*x*A 0 (h*x^2)) := by linarith
    rw [←mul_sub,hdiff]
    field_simp [hs'.ne'] <;> ring
lemma two_log_eq (hμ : UnitExpLaw μ) {r h x : ℝ} (hq : (r,h)∈localDomain) (hx : 0<x) :
    Real.log (density μ (fromLocal (r,h)) x)=localLog r h x := by
  have hQ : 0<Q r h := sub_pos.mpr hq.2.2
  have hA := A_pos 0 (mul_nonneg hq.2.1 (sq_nonneg x))
  rw [density_local μ hμ hq hx,Real.log_mul (by positivity) hA.ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_mul hQ.ne' hx.ne',Real.log_exp]
  unfold localLog
  ring
end
end BKV
