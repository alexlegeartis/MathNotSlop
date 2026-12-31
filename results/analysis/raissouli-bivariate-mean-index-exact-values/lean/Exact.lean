import Source
import VPeak
import RPeak
import R1
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

theorem FV_pos (t:ℝ) : 0<FV t := by unfold FV; exact Real.sqrt_pos.2 (by positivity [Cpos t])
theorem FV_zero : FV 0=1 := by norm_num [FV]
theorem FR2_pos {t:ℝ} (ht:0≤t) : 0<FR2 t := by
  rcases ht.eq_or_lt with he|ht'
  · subst t; simp [FR2]
  · simp [FR2,ht'.ne',div_pos (Tpos ht') ht']
theorem FR2_zero : FR2 0=1 := by simp [FR2]

theorem FV_log (t:ℝ) : Real.log (FV t) = -fV t := by
  unfold FV fV
  rw [Real.log_sqrt (by positivity [Cpos t])]
  have he : (C t+1)/(2*C t)=(2*C t/(C t+1))⁻¹ := by field_simp [show C t≠0 from (Cpos t).ne'] <;> ring
  rw [he,Real.log_inv]
  ring

theorem FR2_log {t:ℝ} (ht:0<t) : Real.log (FR2 t) = -fR t := by
  rw [fR_eq ht]
  unfold FR2
  rw [if_neg ht.ne']
  have he : T t/t=(t/T t)⁻¹ := by field_simp [ht.ne',(Tpos ht).ne'] <;> ring
  rw [he,Real.log_inv]

theorem FV_abs (t:Pos) : |w FV t|=fV t/t := by
  unfold w
  rw [FV_log,neg_div,abs_neg,abs_of_pos (div_pos (fV_pos t.2) t.2)]

theorem FR2_abs (t:Pos) : |w FR2 t|=fR t/t := by
  unfold w
  rw [FR2_log t.2,neg_div,abs_neg,abs_of_pos (div_pos (fR_pos t.2) t.2)]

def VEq (t:ℝ) : Prop :=
  Real.log (2*C t/(1+C t))=t*S t/(C t*(1+C t))

def REq (t:ℝ) : Prop :=
  Real.log (t/T t)=1-2*t/S (2*t)

theorem VEq_iff (t:ℝ) : VEq t ↔ hV t=0 := by
  unfold VEq hV fV fpV
  rw [add_comm 1 (C t)]
  have hp := Cpos t
  have H : C t+1≠0 := by positivity
  constructor <;> intro he
  · field_simp [hp.ne',H] at he ⊢
    linarith
  · field_simp [hp.ne',H] at he ⊢
    linarith

theorem REq_iff {t:ℝ} (ht:0<t) : REq t ↔ hR t=0 := by
  unfold REq hR
  rw [fR_eq ht,Sratio_eq (show 2*t≠0 by linarith)]
  have H := Spos (show 0<2*t by linarith)
  have he : (S (2*t)/(2*t))⁻¹=2*t/S (2*t) := by
    field_simp [ht.ne',H.ne'] <;> ring
  rw [he]
  constructor <;> intro h <;> linarith

theorem V_profile_exact : ∃ τ:ℝ,0<τ ∧ VEq τ ∧
    (∀ t,0<t→VEq t→t=τ) ∧
    profileIndex FV=ENNReal.ofReal (2*C τ*(C τ+1)/S τ) := by
  obtain ⟨τ,hτ,hm,hu,he⟩ := V_peak
  have hp : 0<fpV τ := by rw [← he]; exact div_pos (fV_pos hτ.1) hτ.1
  have hb (t:Pos) : |w FV t|≤fpV τ := by rw [FV_abs,← he]; exact hm t t.2
  have hA : amplitude FV=fpV τ := by
    apply le_antisymm (amp_le hb)
    have H := amp_bound (amp_bdd hb) ⟨τ,hτ.1⟩
    rwa [FV_abs,he] at H
  refine ⟨τ,hτ.1,(VEq_iff τ).mpr hτ.2.1,fun t ht hz=>hτ.unique t ht ((VEq_iff t).mp hz),?_⟩
  rw [index_reciprocal FV_zero (fun t _=>FV_pos t) (amp_bdd hb),hA,← ENNReal.ofReal_inv_of_pos hp]
  congr 1
  unfold fpV
  field_simp [(Cpos τ).ne',(Spos hτ.1).ne',show C τ+1≠0 by positivity [Cpos τ]]
  <;> ring

theorem R2_profile_exact : ∃ τ:ℝ,0<τ ∧ REq τ ∧
    (∀ t,0<t→REq t→t=τ) ∧
    profileIndex FR2=ENNReal.ofReal ((1/τ-2/S (2*τ))⁻¹) := by
  obtain ⟨τ,hτ,hm,hu,he⟩ := R_peak
  have hp : 0<fpR τ := by rw [← he]; exact div_pos (fR_pos hτ.1) hτ.1
  have hb (t:Pos) : |w FR2 t|≤fpR τ := by rw [FR2_abs,← he]; exact hm t t.2
  have hA : amplitude FR2=fpR τ := by
    apply le_antisymm (amp_le hb)
    have H := amp_bound (amp_bdd hb) ⟨τ,hτ.1⟩
    rwa [FR2_abs,he] at H
  refine ⟨τ,hτ.1,(REq_iff hτ.1).mpr hτ.2.1,fun t ht hz=>hτ.unique t ht ((REq_iff ht).mp hz),?_⟩
  rw [index_reciprocal FR2_zero (fun t=>FR2_pos) (amp_bdd hb),hA,← ENNReal.ofReal_inv_of_pos hp]
  rfl

-- The only premises here are regularization identities already explicitly
-- given by Raïssouli, not conjectural index evaluations.
theorem exact_source_indices (P:RegularizationPrior) :
    (∃ τ:ℝ,0<τ ∧ VEq τ ∧ (∀ t,0<t→VEq t→t=τ) ∧
      meanIndex V=ENNReal.ofReal (2*C τ*(C τ+1)/S τ)) ∧
    meanIndex R1=1 ∧
    (∃ τ:ℝ,0<τ ∧ REq τ ∧ (∀ t,0<t→REq t→t=τ) ∧
      meanIndex R2=ENNReal.ofReal ((1/τ-2/S (2*τ))⁻¹)) := by
  rw [meanIndex_eq,profileIndex_congr P.V_eq,meanIndex_eq,profileIndex_congr P.R1_eq,meanIndex_eq,profileIndex_congr P.R2_eq]
  exact ⟨V_profile_exact,R1_index,R2_profile_exact⟩

end Raissouli
