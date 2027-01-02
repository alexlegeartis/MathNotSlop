import Mean

noncomputable section
open scoped Classical ENNReal
namespace PS

-- Strict comparison for the explicit family on the literal source model.
theorem odd_family (r : ℕ) :
    mean (oddPerm r) (start (oddRad r))=(oddRad r:ℝ≥0∞)*(oddRad r+1:ℝ≥0∞) ∧
    mean (Equiv.refl (State (oddRad r))) (start (oddRad r)) <
      mean (oddPerm r) (start (oddRad r)) := by
  refine ⟨odd_mean r,?_⟩
  rw [odd_mean,identity_mean]
  have h : (oddRad r)^2 < (oddRad r)*(oddRad r+1) := by
    have hp := oddRad_pos r
    rw [pow_two,Nat.mul_add,Nat.mul_one]
    omega
  exact_mod_cast h

theorem counterexample_every_odd (n : ℕ) (hn : Odd n) :
    ∃ σ : State n ≃ State n,
      mean σ (start n)=(n:ℝ≥0∞)*(n+1:ℝ≥0∞) ∧
      mean (Equiv.refl (State n)) (start n)<mean σ (start n) := by
  obtain ⟨r,hr⟩ := hn
  have he : n=oddRad r := by unfold oddRad; omega
  subst n
  exact ⟨oddPerm r,odd_family r⟩

-- The stronger finite witness is due to the earlier He paper.
theorem finite_comparison :
    mean perm3 (start 3)=14 ∧
    mean (Equiv.refl (State 3)) (start 3)=9 ∧
    mean (Equiv.refl (State 3)) (start 3)<mean perm3 (start 3) := by
  rw [witness3_mean,identity_mean]
  norm_num

end PS

-- Kernel dependency audit of every public theorem.
#print axioms PS.avg_succ_after
#print axioms PS.avg_sub
#print axioms PS.avg_mul
#print axioms PS.avg_nonneg_on
#print axioms PS.avg_mono_on
#print axioms PS.avg_congr_on
#print axioms PS.bellman_mean
#print axioms PS.run_zero
#print axioms PS.finiteRun_snoc
#print axioms PS.run_succ
#print axioms PS.finiteRun_sum
#print axioms PS.run_stays
#print axioms PS.coin_singleton
#print axioms PS.coin_coord
#print axioms PS.coin_indep
#print axioms PS.prefix_meas
#print axioms PS.prefix_map
#print axioms PS.prefix_singleton
#print axioms PS.prefix_singleton_real
#print axioms PS.survival_meas
#print axioms PS.survival_mass
#print axioms PS.indicatorLive_meas
#print axioms PS.tau_eq_sum
#print axioms PS.tau_meas
#print axioms PS.exitMean_tail
#print axioms PS.exitMean_bellman
#print axioms PS.finite_ae_of_mean
#print axioms PS.clip_mem
#print axioms PS.clip_eq
#print axioms PS.step_absorbs
#print axioms PS.step_interior
#print axioms PS.propose_interior
#print axioms PS.propose_left_false
#print axioms PS.propose_left_true
#print axioms PS.propose_right_false
#print axioms PS.propose_right_true
#print axioms PS.run_agree_before
#print axioms PS.id_nonneg
#print axioms PS.id_bound
#print axioms PS.id_zero
#print axioms PS.id_bellman
#print axioms PS.oddRad_pos
#print axioms PS.oddRad_mod
#print axioms PS.oddRaw_bounds
#print axioms PS.oddInv_bounds
#print axioms PS.oddInv_left
#print axioms PS.oddInv_right
#print axioms PS.oddPerm_val
#print axioms PS.odd_start_inv
#print axioms PS.odd_interior_even
#print axioms PS.odd_step_value
#print axioms PS.odd_step_left
#print axioms PS.odd_step_right
#print axioms PS.odd_invariant
#print axioms PS.label_bounds
#print axioms PS.odd_boundary_label
#print axioms PS.odd_label_pairs
#print axioms PS.odd_label_inj
#print axioms PS.odd_label_surj
#print axioms PS.stopped_run_parity
#print axioms PS.odd_boundary_right
#print axioms PS.odd_first_hit_right
#print axioms PS.odd_pot_nonneg
#print axioms PS.odd_pot_bound
#print axioms PS.odd_pot_zero
#print axioms PS.odd_bellman
#print axioms PS.raw3_bounds
#print axioms PS.inv3_bounds
#print axioms PS.inv3_left
#print axioms PS.inv3_right
#print axioms PS.pot3_bounds
#print axioms PS.pot3_zero
#print axioms PS.pot3_bellman
#print axioms PS.tau_agree
#print axioms PS.mean_eq_stopped
#print axioms PS.raw_tau_meas
#print axioms PS.raw_hit_ae
#print axioms PS.identity_vector
#print axioms PS.identity_mean
#print axioms PS.odd_vector
#print axioms PS.odd_mean
#print axioms PS.witness3_vector
#print axioms PS.witness3_mean
#print axioms PS.odd_family
#print axioms PS.counterexample_every_odd
#print axioms PS.finite_comparison
