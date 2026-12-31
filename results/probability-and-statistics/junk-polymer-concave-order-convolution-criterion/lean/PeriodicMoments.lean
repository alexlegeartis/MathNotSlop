import MarkovField
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

theorem periodic_integral {N : ℕ} [NeZero N] (n : ℕ) (f : ZMod N→ℝ)
    (F : Env (n+1)→ℝ) (hF : Measurable F) :
    (∫ W,F W ∂periodicMeasure n f)=((N:ℝ)⁻¹)*∑ u,F (periodicRow n f u) := by
  unfold periodicMeasure
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac' _ _ hF.stronglyMeasurable,ENNReal.toReal_inv,
      ENNReal.toReal_natCast,smul_eq_mul,Finset.mul_sum]
  · intro u _
    apply Integrable.smul_measure
    · exact integrable_dirac' hF.stronglyMeasurable (by simp)
    · simp [NeZero.ne N]

theorem sum_zmod2 (F : ZMod 2→ℝ) : ∑ u,F u=F 0+F 1 := by
  have H : (Finset.univ : Finset (ZMod 2))={0,1} := by
    apply Finset.ext
    intro u
    constructor
    · intro _
      have hv : u.val<2 := ZMod.val_lt u
      obtain e|e : u.val=0 ∨ u.val=1 := by omega
      · apply mem_insert.mpr; left
        apply ZMod.val_injective; simpa using e
      · apply mem_insert.mpr; right
        apply Finset.mem_singleton.mpr
        apply ZMod.val_injective; exact e.trans ((by decide : (1:ZMod 2).val=1).symm)
    · intro _; exact mem_univ u

  rw [H]
  simp [show (0:ZMod 2)≠1 by decide]

theorem strict_example : 0<p0 (-1) ∧ p0 (-1)<p0 0 ∧ p0 (-1)=p0 1 ∧
    0<q0 (-1) ∧ q0 (-1)<q0 0 ∧ q0 (-1)=q0 1 := by
  norm_num [p0,q0,threeLaw,atomMass]

/-- The actual fair alternating first-row law gives the exact stated means and
    second moments, proving failure for the negative-square concave test. -/
theorem pinned_periodic_moments (n : ℕ) {c : ℝ} (hc : 0<c) (h1 : c<1) :
    partMean p0 (periodicMeasure n (altRow c))=1 ∧
    partMean q0 (periodicMeasure n (altRow c))=1 ∧
    partSecond p0 (periodicMeasure n (altRow c))=1+c^2/25 ∧
    partSecond q0 (periodicMeasure n (altRow c))=1 ∧
    partSecond q0 (periodicMeasure n (altRow c))<partSecond p0 (periodicMeasure n (altRow c)) := by
  have hP : partMean p0 (periodicMeasure n (altRow c))=1 := by
    unfold partMean
    rw [periodic_integral n _ _ (partition_measurable p0).ennreal_toReal]
    simp_rw [(actual_periodic_values n hc h1 _).1]
    rw [sum_zmod2]
    norm_num [show (1:ZMod 2)≠0 by decide]
    try ring
  have hQ : partMean q0 (periodicMeasure n (altRow c))=1 := by
    unfold partMean
    rw [periodic_integral n _ _ (partition_measurable q0).ennreal_toReal]
    simp_rw [(actual_periodic_values n hc h1 _).2]
    rw [sum_zmod2]
    norm_num
  have hP2 : partSecond p0 (periodicMeasure n (altRow c))=1+c^2/25 := by
    unfold partSecond
    rw [periodic_integral n _ _ ((partition_measurable p0).ennreal_toReal.pow_const _)]
    simp_rw [(actual_periodic_values n hc h1 _).1]
    rw [sum_zmod2]
    norm_num [show (1:ZMod 2)≠0 by decide]
    try ring
  have hQ2 : partSecond q0 (periodicMeasure n (altRow c))=1 := by
    unfold partSecond
    rw [periodic_integral n _ _ ((partition_measurable q0).ennreal_toReal.pow_const _)]
    simp_rw [(actual_periodic_values n hc h1 _).2]
    rw [sum_zmod2]
    norm_num
  exact ⟨hP,hQ,hP2,hQ2,by rw [hP2,hQ2]; nlinarith [sq_pos_of_pos hc]⟩

end
end Junk

