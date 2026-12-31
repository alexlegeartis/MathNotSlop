import Example
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

-- Explicit integral of the unique sigma-regular mean specified by an
-- admissible continuous regularized profile (Raissouli, Lemma 2.3).
def fromZ (Z:ℝ→ℝ) (a b:ℝ) : ℝ :=
  if a=b then a else (b-a)/(∫ u in (1:ℝ)..(b/a), (1/u)*Z ((u^2+1)/(2*u)))

def ZAdmissible (Z:ℝ→ℝ) : Prop :=
  ∀ z:ℝ,1≤z→z-Real.sqrt (z^2-1)≤Z z ∧ Z z≤z+Real.sqrt (z^2-1)

def M1 := fromZ ZA
def M2 := fromZ ZT
def M12 := fromZ (product ZA ZT)

-- Lemma 2.3, Theorem B: recover F_m via the printed explicit integral.
def ProfileRepresentationPrior : Prop :=
  ∀ Z:ℝ→ℝ,ContinuousOn Z (Ici 1)→ZAdmissible Z→
    ∀ t:ℝ,0≤t→ reg (fromZ Z) t=Z (C t)

theorem zAdmissible_of_expAllowed {Z:ℝ→ℝ} (H:expAllowed (Z ∘ C) 1) :
    ZAdmissible Z := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := cosh_surj hz
  rw [(cosh_bounds ht).1,(cosh_bounds ht).2]
  simpa [Function.comp_def] using H t ht

theorem ZA_cont : ContinuousOn ZA (Ici 1) := by
  unfold ZA
  apply (continuousOn_const.div (continuous_id.add continuous_const).continuousOn
    (fun z hz=>by change z+1≠0; have hh:1≤z:=hz; linarith)).rpow_const
  intro z hz
  left
  have hh : 1≤z := hz
  change 2/(z+1)≠0
  exact (div_pos (by norm_num) (by linarith)).ne'

theorem ZT_cont : ContinuousOn ZT (Ici 1) := by
  unfold ZT
  apply continuous_id.continuousOn.rpow_const
  intro z hz
  left
  have hh : 1≤z := hz
  positivity

theorem ZA_admissible : ZAdmissible ZA := by
  apply zAdmissible_of_expAllowed
  apply (allowed_iff PA_zero (fun t _=>PA_pos t) (by norm_num : (0:ℝ)≤1)).mpr
  intro t
  have H := PA_bound t
  linarith

theorem ZT_admissible : ZAdmissible ZT := by
  apply zAdmissible_of_expAllowed
  apply (allowed_iff PT_zero (fun t _=>PT_pos t) (by norm_num : (0:ℝ)≤1)).mpr
  intro t
  have H := PT_bound t
  linarith

theorem Zprod_admissible : ZAdmissible (product ZA ZT) := by
  apply zAdmissible_of_expAllowed
  have h0 : product PA PT 0=1 := by simp [product,PA_zero,PT_zero]
  have hpos : ∀ t:ℝ,0≤t→0<product PA PT t := fun t _=>mul_pos (PA_pos t) (PT_pos t)
  apply (allowed_iff h0 hpos (by norm_num : (0:ℝ)≤1)).mpr
  intro t
  have H := amp_bound (product_bdd (fun t _=>PA_pos t) (fun t _=>PT_pos t)
    (amp_bdd PA_bound) (amp_bdd PT_bound)) t
  rw [PA_PT_amp] at H
  linarith

theorem example_actual_means (P:ProfileRepresentationPrior) :
    meanIndex M1=3 ∧ meanIndex M2=3 ∧ meanIndex M12=ENNReal.ofReal (3/2) ∧
    ¬∃ q:ℝ,0≤q ∧ ∀ t:ℝ,0≤t→ reg M2 t=(reg M1 t)^q := by
  have H1 : ∀ t,0≤t→ reg M1 t=PA t := P ZA ZA_cont ZA_admissible
  have H2 : ∀ t,0≤t→ reg M2 t=PT t := P ZT ZT_cont ZT_admissible
  have H12 : ∀ t,0≤t→ reg M12 t=product PA PT t :=
    P (product ZA ZT) (ZA_cont.mul ZT_cont) Zprod_admissible
  rw [meanIndex_eq,profileIndex_congr H1,meanIndex_eq,profileIndex_congr H2,
    meanIndex_eq,profileIndex_congr H12]
  obtain ⟨h1,h2,h12,hn⟩ := example_indices
  refine ⟨h1,h2,h12,?_⟩
  rintro ⟨q,hq,h⟩
  apply hn
  refine ⟨q,hq,fun t ht=>?_⟩
  simpa only [H1 t ht,H2 t ht] using h t ht

-- Exact statement for arbitrary source-compatible means: sigma-regularity
-- supplies the three profile conditions; compatibility supplies the product.
theorem source_triangle_equality
    (m1 m2 m12:Mean)
    (h10:reg m1 0=1) (h20:reg m2 0=1)
    (h1p:∀ t,0≤t→0<reg m1 t) (h2p:∀ t,0≤t→0<reg m2 t)
    (h1a:expAllowed (reg m1) 1) (h2a:expAllowed (reg m2) 1)
    (hcomp:∀ t,0≤t→ reg m12 t=product (reg m1) (reg m2) t) :
    (meanIndex m12)⁻¹=(meanIndex m1)⁻¹+(meanIndex m2)⁻¹ ↔
      ∃ s:ℝ,(s=1∨s= -1)∧∃ seq:ℕ→Pos,
        Tendsto (fun n=>s*w (reg m1) (seq n)) atTop (𝓝 (amplitude (reg m1))) ∧
        Tendsto (fun n=>s*w (reg m2) (seq n)) atTop (𝓝 (amplitude (reg m2))) := by
  have hb1 := amp_bdd (fun t=>by simpa using (allowed_iff h10 h1p (by norm_num : (0:ℝ)≤1)).mp h1a t)
  have hb2 := amp_bdd (fun t=>by simpa using (allowed_iff h20 h2p (by norm_num : (0:ℝ)≤1)).mp h2a t)
  have hbp := product_bdd h1p h2p hb1 hb2
  have hp0 : product (reg m1) (reg m2) 0=1 := by simp [product,h10,h20]
  have hpp : ∀ t,0≤t→0<product (reg m1) (reg m2) t := fun t ht=>mul_pos (h1p t ht) (h2p t ht)
  rw [meanIndex_eq,profileIndex_congr hcomp,meanIndex_eq,meanIndex_eq,
    reciprocal_index hp0 hpp hbp,reciprocal_index h10 h1p hb1,reciprocal_index h20 h2p hb2,
    ← ENNReal.ofReal_add (amp_nonneg hb1) (amp_nonneg hb2)]
  rw [← amplitude_equality_iff h1p h2p hb1 hb2]
  constructor
  · intro h
    have H := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (amp_nonneg hbp),
      ENNReal.toReal_ofReal (add_nonneg (amp_nonneg hb1) (amp_nonneg hb2))] at H
  · intro h
    rw [h]

end Raissouli
