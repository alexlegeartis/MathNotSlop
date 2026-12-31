import Source
import Equality
import NoPower
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

def ZA (z:ℝ) : ℝ := (2/(z+1))^(1/3:ℝ)
def ZT (z:ℝ) : ℝ := z^(-1/3:ℝ)
def PA (t:ℝ) : ℝ := ZA (C t)
def PT (t:ℝ) : ℝ := ZT (C t)

theorem PA_pos (t:ℝ) : 0<PA t := by unfold PA ZA; exact Real.rpow_pos_of_pos (by positivity [Cpos t]) _
theorem PT_pos (t:ℝ) : 0<PT t := by unfold PT ZT; exact Real.rpow_pos_of_pos (Cpos t) _
theorem PA_zero : PA 0=1 := by norm_num [PA,ZA]
theorem PT_zero : PT 0=1 := by norm_num [PT,ZT]

theorem PA_log (t:ℝ) : Real.log (PA t)= -(1/3:ℝ)*Real.log ((C t+1)/2) := by
  unfold PA ZA
  rw [Real.log_rpow (by positivity [Cpos t] : 0<2/(C t+1))]
  have H : 2/(C t+1)=((C t+1)/2)⁻¹ := by field_simp [show C t+1≠0 by positivity [Cpos t]]
  rw [H,Real.log_inv]
  ring

theorem PT_log (t:ℝ) : Real.log (PT t)= -(1/3:ℝ)*Real.log (C t) := by
  unfold PT ZT
  rw [Real.log_rpow (Cpos t)]
  ring

theorem C_ge_exp_half (t:ℝ) : Real.exp t/2≤C t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

theorem logC_bounds {t:ℝ} (ht:0≤t) :
    0≤Real.log (C t) ∧ t-Real.log 2≤Real.log (C t) ∧ Real.log (C t)≤t := by
  refine ⟨Real.log_nonneg (Cone t),?_ ,?_⟩
  · have H := Real.log_le_log (show 0<Real.exp t/2 by positivity) (C_ge_exp_half t)
    rwa [Real.log_div (Real.exp_ne_zero _) (by norm_num),Real.log_exp] at H
  · have H := Real.log_le_log (Cpos t) (C_le_exp ht)
    rwa [Real.log_exp] at H

theorem logCA_bounds {t:ℝ} (ht:0≤t) :
    0≤Real.log ((C t+1)/2) ∧ t-Real.log 4≤Real.log ((C t+1)/2) ∧
    Real.log ((C t+1)/2)≤t := by
  have hc := Cpos t
  refine ⟨Real.log_nonneg (by linarith [Cone t]),?_ ,?_⟩
  · have h : Real.exp t/4≤(C t+1)/2 := by linarith [C_ge_exp_half t]
    have H := Real.log_le_log (show 0<Real.exp t/4 by positivity) h
    rwa [Real.log_div (Real.exp_ne_zero _) (by norm_num),Real.log_exp] at H
  · have h : (C t+1)/2≤Real.exp t := by linarith [C_le_exp ht,Cone t]
    have H := Real.log_le_log (show 0<(C t+1)/2 by positivity) h
    rwa [Real.log_exp] at H

theorem PA_abs (t:Pos) : |w PA t|=Real.log ((C t+1)/2)/(3*t) := by
  unfold w
  rw [PA_log]
  have H := (logCA_bounds t.2.le).1
  have h : -(1/3:ℝ)*Real.log ((C t+1)/2)/(t:ℝ)≤0 := by
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) H) t.2.le
  rw [abs_of_nonpos h]
  ring

theorem PT_abs (t:Pos) : |w PT t|=Real.log (C t)/(3*t) := by
  unfold w
  rw [PT_log]
  have H := (logC_bounds t.2.le).1
  have h : -(1/3:ℝ)*Real.log (C t)/(t:ℝ)≤0 := by
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) H) t.2.le
  rw [abs_of_nonpos h]
  ring

theorem PA_bound (t:Pos) : |w PA t|≤1/3 := by
  rw [PA_abs]
  exact (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) t.2)).mpr (by linarith [(logCA_bounds t.2.le).2.2])
theorem PT_bound (t:Pos) : |w PT t|≤1/3 := by
  rw [PT_abs]
  exact (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) t.2)).mpr (by linarith [(logC_bounds t.2.le).2.2])

theorem approx_both (ε:ℝ) (hε:0<ε) :
    ∃ t:Pos,1/3-ε< -w PA t ∧ 1/3-ε< -w PT t := by
  let t:ℝ := 1+(|Real.log 4|+|Real.log 2|+1)/ε
  have ht : 0<t := by unfold t; positivity
  have h1 : Real.log 4<3*t*ε := by
    have H : ε*t=ε+(|Real.log 4|+|Real.log 2|+1) := by
      unfold t
      field_simp [hε.ne']
      <;> ring
    nlinarith [le_abs_self (Real.log 4),abs_nonneg (Real.log 2)]
  have h2 : Real.log 2<3*t*ε := by
    have H : ε*t=ε+(|Real.log 4|+|Real.log 2|+1) := by
      unfold t
      field_simp [hε.ne']
      <;> ring
    nlinarith [le_abs_self (Real.log 2),abs_nonneg (Real.log 4)]
  refine ⟨⟨t,ht⟩,?_ ,?_⟩
  · unfold w
    rw [PA_log]
    have he : -(-(1/3:ℝ)*Real.log ((C t+1)/2)/t)=Real.log ((C t+1)/2)/(3*t) := by ring
    change 1/3-ε< -(-(1/3:ℝ)*Real.log ((C t+1)/2)/t)
    rw [he]
    apply (lt_div_iff₀ (by positivity : 0<3*t)).mpr
    nlinarith [(logCA_bounds ht.le).2.1]
  · unfold w
    rw [PT_log]
    have he : -(-(1/3:ℝ)*Real.log (C t)/t)=Real.log (C t)/(3*t) := by ring
    change 1/3-ε< -(-(1/3:ℝ)*Real.log (C t)/t)
    rw [he]
    apply (lt_div_iff₀ (by positivity : 0<3*t)).mpr
    nlinarith [(logC_bounds ht.le).2.1]

theorem PA_amp : amplitude PA=1/3 := by
  apply le_antisymm (amp_le PA_bound)
  by_contra! h
  obtain ⟨t,h1,_⟩ := approx_both ((1/3-amplitude PA)/2) (by linarith)
  have H := abs_le.mp (amp_bound (amp_bdd PA_bound) t)
  linarith [H.1]
theorem PT_amp : amplitude PT=1/3 := by
  apply le_antisymm (amp_le PT_bound)
  by_contra! h
  obtain ⟨t,_,h2⟩ := approx_both ((1/3-amplitude PT)/2) (by linarith)
  have H := abs_le.mp (amp_bound (amp_bdd PT_bound) t)
  linarith [H.1]

theorem PA_PT_amp : amplitude (product PA PT)=2/3 := by
  have H := equality_of_near (fun t _=>PA_pos t) (fun t _=>PT_pos t)
    (amp_bdd PA_bound) (amp_bdd PT_bound) (s:= -1) (Or.inr rfl)
  have h : MeanAux.near (w PA) (w PT) (amplitude PA) (amplitude PT) (-1) := by
    rw [PA_amp,PT_amp]
    intro ε hε
    obtain ⟨t,h1,h2⟩ := approx_both ε hε
    exact ⟨t,by linarith,by linarith⟩
  rw [H h,PA_amp,PT_amp]
  ring

theorem PA_PT_no_power (q:ℝ) :
    ¬∀ t:ℝ,0≤t→PT t=(PA t)^q := by
  intro H
  apply MeanAux.no_power q
  intro z hz
  obtain ⟨t,ht,hzt⟩ := cosh_surj hz.le
  have He := congrArg Real.log (H t ht)
  rw [Real.log_rpow (PA_pos t),PA_log,PT_log,hzt] at He
  linarith

-- Explicit source-compatible example at regularized-function level.
theorem example_indices :
    profileIndex PA=3 ∧ profileIndex PT=3 ∧ profileIndex (product PA PT)=ENNReal.ofReal (3/2) ∧
    ¬∃ q:ℝ,0≤q ∧ ∀ t:ℝ,0≤t→PT t=(PA t)^q := by
  have hPA := index_reciprocal PA_zero (fun t _=>PA_pos t) (amp_bdd PA_bound)
  have hPT := index_reciprocal PT_zero (fun t _=>PT_pos t) (amp_bdd PT_bound)
  have hP0 : product PA PT 0=1 := by simp [product,PA_zero,PT_zero]
  have hPpos : ∀ t:ℝ,0≤t→0<product PA PT t := fun t _=>mul_pos (PA_pos t) (PT_pos t)
  have hP := index_reciprocal hP0 hPpos (product_bdd (fun t _=>PA_pos t) (fun t _=>PT_pos t)
    (amp_bdd PA_bound) (amp_bdd PT_bound))
  rw [hPA,PA_amp,hPT,PT_amp,hP,PA_PT_amp,← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<1/3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2/3)]
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  rintro ⟨q,hq,H⟩
  exact PA_PT_no_power q H

end Raissouli
