import Stages
import Size
import Tail
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

lemma center_norm : ‖center‖=1/2 := by norm_num [center]
lemma delta_eq : delta=1/2^20 := by norm_num [delta]
lemma delta_pos : 0<delta := by rw [delta_eq]; positivity
lemma K_avoids (z : ℂ) (hz : z∈K) : 1/4≤‖z‖ ∧ ‖z‖≤3/4 := by
  have H := Metric.mem_closedBall.mp hz
  rw [dist_eq_norm,delta_eq] at H
  have h1 := norm_sub_norm_le z center
  have h2 := norm_sub_norm_le center z
  rw [norm_sub_rev] at h2
  rw [center_norm] at h1 h2
  constructor <;> linarith
lemma U_subset_K : U⊆K := Metric.ball_subset_closedBall
lemma norm_pos_on_K {z : ℂ} (hz : z∈K) : z≠0 := by
  intro h; subst z; have := (K_avoids 0 hz).1; norm_num at this

lemma eval_taylor (a : ℕ→ℂ) (k : ℕ) (z : ℂ) :
    (∑ l∈range (k+1),C (a l)*(X-C center)^l : ℂ[X]).eval z =
      ∑ l∈range (k+1),a l*(z-center)^l := by simp [eval_finsetSum]

theorem makeCorrection (ta : TaylorInput) (co : CoeffInput) (s : Stage) :
    Nonempty (Correction s) := by
  let h : ℂ→ℂ := fun z=>-s.p.eval z/z^(s.m+1)
  -- Use the actual rational function only on a disk avoiding zero.
  have hz (z : ℂ) (hz : z∈Metric.ball center (3/8)) : z≠0 := by
    intro H
    subst z
    have H := Metric.mem_ball.mp hz
    rw [dist_zero_left,center_norm] at H
    norm_num at H
  have hh : DifferentiableOn ℂ h (Metric.ball center (3/8)) := by
    unfold h
    apply s.p.differentiable.differentiableOn.neg.div
    · exact differentiableOn_id.pow _
    · intro z hz'; exact pow_ne_zero _ (hz z hz')
  obtain ⟨A,hA⟩ := bddAbove_def.mp ((isCompact_sphere center (1/4)).bddAbove_image
    (hh.continuousOn.mono (by intro z hz; exact Metric.mem_ball.mpr (by rw [Metric.mem_sphere.mp hz]; norm_num))).norm)
  obtain ⟨B,hB⟩ := bddAbove_def.mp ((isCompact_sphere (0:ℂ) 1).bddAbove_image
    s.p.continuous.continuousOn.norm)
  let A' := max A 0
  let B' := max B 0
  have ha : 0≤A' := le_max_right _ _
  have hb : 0≤B' := le_max_right _ _
  obtain ⟨a,ha',hs⟩ := ta h center (1/4) (3/8) A' (by norm_num) (by norm_num) hh
    (fun z hz=>(hA _ ⟨z,Metric.mem_sphere.mpr hz,rfl⟩).trans (le_max_left _ _))
  have hcoef (n : ℕ) : ‖a n‖≤A'*4^n := by simpa using ha' n
  obtain ⟨k,hk,hk1,hk2⟩ := ShiftCoord.choose_size s.m ha hb
  let D := s.m+1+k
  let T : ℂ[X] := ∑ l∈range (k+1),C (a l)*(X-C center)^l
  let Q : ℂ[X] := s.p+X^(s.m+1)*T
  have hD : 4*(s.m+1)≤D := by unfold D; omega
  have hT : T.natDegree≤k := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := mem_range.mp hi
    calc
      _ ≤ (C (a i)).natDegree+((X-C center)^i).natDegree := natDegree_mul_le
      _ ≤ 0+i*1 := by
        apply Nat.add_le_add (by simp)
        exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_X_sub_C_le center))
      _ ≤ k := by omega
  have hdeg : Q.natDegree≤D := by
    unfold Q
    apply natDegree_add_le_of_degree_le
    · exact s.deg.trans (by unfold D; omega)
    · exact natDegree_mul_le.trans (by
        rw [natDegree_X_pow]
        exact Nat.add_le_add_left hT _)
  have hpref (i : ℕ) (hi : i≤s.m) : Q.coeff i=s.p.coeff i := by
    rw [show Q=s.p+X^(s.m+1)*T by rfl,coeff_add,coeff_X_pow_mul',if_neg (by omega),add_zero]
  have hcircle (z : ℂ) (hz : ‖z‖=1) : ‖Q.eval z‖≤Real.exp (3*(D:ℝ)) := by
    have hbz : ‖s.p.eval z‖≤B' :=
      (hB _ ⟨z,Metric.mem_sphere.mpr (by simpa only [dist_zero_right] using hz),rfl⟩).trans (le_max_left _ _)
    have hTz : ‖T.eval z‖≤A'*∑ l∈range (k+1),(6:ℝ)^l := by
      rw [show T.eval z=∑ l∈range (k+1),a l*(z-center)^l from eval_taylor a k z]
      exact ShiftCoord.tay_circle ha hcoef hz k
    simp only [Q,eval_add,eval_mul,eval_pow,eval_X]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,hz,one_pow,one_mul]
    exact (add_le_add hbz hTz).trans (by simpa only [D,Nat.cast_add,Nat.cast_one] using hk1)
  have hsmall (z : ℂ) (hzK : z∈K) : ‖Q.eval z‖≤Real.exp (-8*(D:ℝ)) := by
    have H := Metric.mem_closedBall.mp hzK
    rw [dist_eq_norm,delta_eq] at H
    have hq : 4*‖z-center‖≤(1:ℝ)/2^18 := by linarith
    have hquarter : ‖z-center‖<1/4 := by linarith
    have hseries := hs (z-center) hquarter
    rw [show center+(z-center)=z by ring] at hseries
    have ht := ShiftCoord.tay_tail ha hcoef hq (by norm_num) hseries k
    rw [← eval_taylor a k z] at ht
    change ‖h z-T.eval z‖≤_ at ht
    rw [norm_sub_rev] at ht
    have he : Q.eval z=z^(s.m+1)*(T.eval z-h z) := by
      simp only [Q,eval_add,eval_mul,eval_pow,eval_X]
      unfold h
      field_simp [(norm_pos_on_K hzK)]
      ring
    rw [he,norm_mul,norm_pow]
    have hn : ‖z‖^(s.m+1)≤1 := pow_le_one₀ (norm_nonneg _) ((K_avoids z hzK).2.trans (by norm_num))
    refine (mul_le_of_le_one_left (norm_nonneg _) hn).trans (ht.trans ?_)
    simpa only [D,Nat.cast_add,Nat.cast_one] using hk2
  exact ⟨⟨D,Q,hD,hdeg,hpref,fun i=>by simpa using co Q 1 _ (by norm_num) hcircle i,hsmall⟩⟩

end
end Bourhim
