import SourceScope
namespace GammaRatio

/-- All claims in Note 1207, together with the original diagonal case. The
five explicit structures contain only the separately sourced classical inputs. -/
theorem qi_agarwal_gamma_ratio_classification (p : LogGammaPrior) (lp : LaplaceTheory)
    (ct : ClassesTheory) (gp : GammaTheory) (cv : KernelLogConvex) :
  (∀ h a : ℝ, 0 < h → 0 < a →
    (BF (R h a) ↔ a ≤ min 1 (1/h)) ∧ (CBF (R h a) ↔ a ≤ 1/(⌈h⌉₊:ℝ))) ∧
  (∀ s t : ℝ, (BF (Wnorm s t) ↔ 1 ≤ |s-t|) ∧
    (CBF (Wnorm s t) ↔ ∃ n : ℕ, 0 < n ∧ |s-t| = (n:ℝ))) ∧
  (∀ h : ℝ, 0 < h → (CM (P h) ↔ 1 ≤ h) ∧ (CM (Q h) ↔ h = 1)) ∧
  (∀ s t : ℝ, s ≠ t → (CM (Pnorm s t) ↔ 1 ≤ |s-t|) ∧ (CM (Qnorm s t) ↔ |s-t| = 1)) ∧
  ¬BF diagonal := by
  refine ⟨fun h a hh ha => exact_classification p lp ct gp cv hh ha,
       fun s t => source_W_exact p lp ct gp cv s t,
       fun h hh => ⟨P_cm_iff p lp ct gp cv hh,Q_cm_iff gp hh⟩,
       fun s t hst => source_PQ_exact p lp ct gp cv hst,
       diagonal_not_bernstein ct gp⟩

#print axioms q_cont
#print axioms q_le_one
#print axioms uq_increasing
#print axioms phase_limit
#print axioms phase_bounds
#print axioms phase_near_ceiling
#print axioms powerExt_holo
#print axioms powerExt_real
#print axioms slit_unique
#print axioms pick_sufficient
#print axioms pick_necessary_within_BF
#print axioms A_bounds
#print axioms A_mono
#print axioms A_identity
#print axioms A_laplace
#print axioms R_hasDeriv
#print axioms G_div_cm
#print axioms P_hasDeriv
#print axioms G_Bernstein_gt_one
#print axioms bf_sufficient
#print axioms ratio_near_zero
#print axioms R_div_zero
#print axioms R_div_top
#print axioms bf_necessary
#print axioms exact_classification
#print axioms omega_scaled_limit
#print axioms Q_div_limit_small
#print axioms Q_negative_large
#print axioms P_cm_iff
#print axioms Q_cm_iff
#print axioms diagonal_not_bernstein
#print axioms normalized_gap
#print axioms Wnorm_gap
#print axioms source_W_exact
#print axioms source_PQ_exact
#print axioms qi_agarwal_gamma_ratio_classification

end GammaRatio
