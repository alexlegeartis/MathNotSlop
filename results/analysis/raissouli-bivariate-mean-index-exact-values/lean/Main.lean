import Exact
import Companion
import VRegular
import RRegular
import Representation
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

theorem regularization_proved : RegularizationPrior :=
  ⟨fun t _=>V_reg_direct t,fun t _=>R1_reg_direct t,fun t _=>R2_reg_direct t⟩

theorem problems_2_3 :
    (∃ τ:ℝ,0<τ ∧ VEq τ ∧ (∀ t,0<t→VEq t→t=τ) ∧
      meanIndex V=ENNReal.ofReal (2*C τ*(C τ+1)/S τ)) ∧
    meanIndex R1=1 ∧
    (∃ τ:ℝ,0<τ ∧ REq τ ∧ (∀ t,0<t→REq t→t=τ) ∧
      meanIndex R2=ENNReal.ofReal ((1/τ-2/S (2*τ))⁻¹)) :=
  exact_source_indices regularization_proved

theorem problem_1_example :
    meanIndex M1=3 ∧ meanIndex M2=3 ∧ meanIndex M12=ENNReal.ofReal (3/2) ∧
    ¬∃ q:ℝ,0≤q ∧ ∀ t:ℝ,0≤t→ reg M2 t=(reg M1 t)^q :=
  example_actual_means representation_direct

-- The actual integral means are profile-compatible.
theorem example_compatible : ∀ t:ℝ,0≤t→ reg M12 t=product (reg M1) (reg M2) t := by
  intro t ht
  have H1 := representation_direct ZA ZA_cont ZA_admissible t ht
  have H2 := representation_direct ZT ZT_cont ZT_admissible t ht
  have H12 := representation_direct (product ZA ZT) (ZA_cont.mul ZT_cont) Zprod_admissible t ht
  change reg M1 t=PA t at H1
  change reg M2 t=PT t at H2
  change reg M12 t=product PA PT t at H12
  rw [H12]
  unfold product
  rw [H1,H2]

theorem example_reciprocal_equality :
    (meanIndex M12)⁻¹=(meanIndex M1)⁻¹+(meanIndex M2)⁻¹ := by
  obtain ⟨h1,h2,h12,_⟩ := problem_1_example
  have h3 : (3:ENNReal)=ENNReal.ofReal (3:ℝ) := by norm_num
  rw [h1,h2,h12,h3,← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<3/2),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<3)]
  norm_num [← ENNReal.ofReal_add]

theorem source_reciprocal (m:Mean)
    (h0:reg m 0=1) (hp:∀ t,0≤t→0<reg m t) (ha:zAllowed m 1) :
    (meanIndex m)⁻¹=ENNReal.ofReal (amplitude (reg m)) ∧ 1≤meanIndex m := by
  have he := (zAllowed_iff m 1).mp ha
  have hb : ∀ t:Pos,|w (reg m) t|≤1 := by
    intro t
    simpa using (allowed_iff h0 hp (by norm_num : (0:ℝ)≤1)).mp he t
  rw [meanIndex_eq]
  refine ⟨reciprocal_index h0 hp (amp_bdd hb),?_⟩
  have hh : (1:ℝ)∈indexSet (reg m) := (mem_indexSet h0 hp (amp_bdd hb) 1).mpr
    ⟨by norm_num,by simpa using amp_le hb⟩
  have H : ENNReal.ofReal 1≤profileIndex (reg m) := le_sSup ⟨1,hh,rfl⟩
  simpa using H

theorem source_triangle_inequality
    (m1 m2 m12:Mean)
    (h10:reg m1 0=1) (h20:reg m2 0=1)
    (h1p:∀ t,0≤t→0<reg m1 t) (h2p:∀ t,0≤t→0<reg m2 t)
    (h1a:expAllowed (reg m1) 1) (h2a:expAllowed (reg m2) 1)
    (hcomp:∀ t,0≤t→ reg m12 t=product (reg m1) (reg m2) t) :
    (meanIndex m12)⁻¹≤(meanIndex m1)⁻¹+(meanIndex m2)⁻¹ := by
  have hb1 := amp_bdd (fun t=>by simpa using (allowed_iff h10 h1p (by norm_num : (0:ℝ)≤1)).mp h1a t)
  have hb2 := amp_bdd (fun t=>by simpa using (allowed_iff h20 h2p (by norm_num : (0:ℝ)≤1)).mp h2a t)
  have hbp := product_bdd h1p h2p hb1 hb2
  have hp0 : product (reg m1) (reg m2) 0=1 := by simp [product,h10,h20]
  have hpp : ∀ t,0≤t→0<product (reg m1) (reg m2) t := fun t ht=>mul_pos (h1p t ht) (h2p t ht)
  rw [meanIndex_eq,profileIndex_congr hcomp,meanIndex_eq,meanIndex_eq,
    reciprocal_index hp0 hpp hbp,reciprocal_index h10 h1p hb1,reciprocal_index h20 h2p hb2,
    ← ENNReal.ofReal_add (amp_nonneg hb1) (amp_nonneg hb2)]
  exact ENNReal.ofReal_le_ofReal (amplitude_triangle h1p h2p hb1 hb2)

#print axioms problems_2_3
#print axioms source_triangle_equality
#print axioms source_triangle_inequality
#print axioms source_reciprocal
#print axioms example_compatible
#print axioms example_reciprocal_equality
#print axioms representation_direct
#print axioms problem_1_example
#print axioms reciprocal_index
#print axioms meanIndex_eq
#print axioms V_reg_direct
#print axioms R1_reg_direct
#print axioms R2_reg_direct
end Raissouli
