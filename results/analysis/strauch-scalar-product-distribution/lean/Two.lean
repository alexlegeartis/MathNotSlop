import Smooth
import Dilog
import Endpoint
import LogPair
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace Strauch
noncomputable section

/-- D(y) = Li₂(-y), classical on y≥0. DLMF 25.12.2 implies derivative
    for positive y; DLMF 25.12.4 at z=-1 gives D(1)=-π²/12; DLMF 25.12.1 gives continuity at 0 and D(0)=0. -/
structure DilogFacts (D : ℝ→ℝ) : Prop where
  deriv : ∀ y > 0, HasDerivAt D (-log (1+y)/y) y
  cont0 : ContinuousAt D 0
  zero : D 0 = 0
  one : D 1 = -π^2/12

def B2 (D : ℝ→ℝ) (y : ℝ) : ℝ := log y * log (1+y) + D y

theorem B2_deriv (D : ℝ→ℝ) (P : DilogFacts D) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (B2 D) (log y/(1+y)) y := by
  have hh := ((Real.hasDerivAt_log hy.ne').mul
    (((hasDerivAt_id' y).const_add 1).log (by linarith : 1+y ≠ 0))).add (P.deriv y hy)
  convert hh using 1 <;> try rfl
  all_goals field_simp <;> ring

theorem B2_one (D : ℝ→ℝ) (P : DilogFacts D) : B2 D 1 = -π^2/12 := by
  simp [B2,P.one]

theorem H2_B2 (D : ℝ→ℝ) (P : DilogFacts D) (y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    H 2 (1+y) = 2*(B2 D 1 - B2 D y) := by
  by_cases he : y = 1
  · rw [he]
    rw [H_zero_above 1 (1+1) (by norm_num)]
    ring
  · have hy' : y < 1 := lt_of_le_of_ne hy1 he
    have hh := H_eq_rec 1 (1+y) (by linarith) (by norm_num; linarith)
    rw [hh]
    have heq : (∫ t in (1+y)..2, diff (H 1) t/t) =
        ∫ t in (1+y)..2, log (t-1)/t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : 1+y ≤ 2)] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have ht2 : t-1 ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.2]⟩
      change diff (H 1) t/t = log (t-1)/t
      rw [diff,H1_eq_pdf]
      simp [pdf,pdf_zero_outside t (show t ∉ Ioc 0 1 by intro h; linarith [h.2]),ht2,
        show t ∉ Ioc 0 1 by intro h; linarith [h.2]]
    norm_num
    rw [heq]
    have hshift : (∫ t in (1+y)..2, log (t-1)/t) = ∫ z in y..1, log z/(1+z) := by
      have hh := intervalIntegral.integral_comp_sub_right (fun z : ℝ => log z/(1+z)) (a:=1+y) (b:=2) 1
      simp only [show (1+y)-1=y by ring,show (2:ℝ)-1=1 by norm_num] at hh
      rw [← hh]
      apply intervalIntegral.integral_congr
      intro t _; congr 1 <;> ring
    rw [hshift]
    congr 1
    have hder : ∀ z ∈ uIcc y 1, HasDerivAt (B2 D) (log z/(1+z)) z := by
      intro z hz
      rw [uIcc_of_le hy1] at hz
      exact B2_deriv D P z (hy.trans_le hz.1)
    have hi : IntervalIntegrable (fun z => log z/(1+z)) volume y 1 := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div
      · exact continuousOn_log.mono (by intro z hz; rw [uIcc_of_le hy1] at hz; exact (hy.trans_le hz.1).ne')
      · fun_prop
      · intro z hz; rw [uIcc_of_le hy1] at hz; linarith [hz.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi

theorem H2_original (D : ℝ→ℝ) (P : DilogFacts D) (y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    H 2 (1+y) = -π^2/6 - 2*log y*log (1+y) - 2*D y := by
  rw [H2_B2 D P y hy hy1,B2_one D P,B2]
  ring

theorem int_H2 (a b : ℝ) : IntervalIntegrable (H 2) volume a b :=
  (H_integrable 1).intervalIntegrable
theorem weighted_H2 (x a b : ℝ) :
    IntervalIntegrable (fun t => (x-t)*H 2 t) volume a b :=
  (int_H2 a b).continuousOn_mul (continuous_const.sub continuous_id).continuousOn

theorem g2_left (Q : DirichletIntegral) (U : LaplaceUniqueness) (x : ℝ) (hx : 0 ≤ x) :
    g 2 x = ∫ t in 0..x, (x-t)*H 2 t := by
  have hh := smooth_formula 1 x hx
  rw [← g_smooth Q U 1] at hh
  simpa using hh

theorem H2_mass_zero (Q : DirichletIntegral) (U : LaplaceUniqueness) :
    ∫ t in (0:ℝ)..2, H 2 t = 0 := by
  have h2 := g2_left Q U 2 (by norm_num)
  rw [g_one 2 (by norm_num) 2 (by norm_num)] at h2
  have h3 := g2_left Q U 3 (by norm_num)
  rw [g_one 2 (by norm_num) 3 (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (weighted_H2 3 0 2) (weighted_H2 3 2 3)] at h3
  have hz : (∫ t in (2:ℝ)..3, (3-t)*H 2 t) = 0 := by
    have hzero : (∫ t in (2:ℝ)..3, (3-t)*H 2 t) = ∫ _ in (2:ℝ)..3, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (2:ℝ) ≤ 3)] at ht
      change (3-t)*H 2 t = 0
      rw [H_zero_above 1 t (by simpa using ht.1),mul_zero]
    simpa using hzero
  rw [hz,add_zero] at h3
  have hsub := intervalIntegral.integral_sub (weighted_H2 3 0 2) (weighted_H2 2 0 2)
  rw [← h3,← h2,sub_self] at hsub
  have heq : (fun t : ℝ => (3-t)*H 2 t - (2-t)*H 2 t) = H 2 := by funext t; ring
  rwa [heq] at hsub

theorem g2_right (Q : DirichletIntegral) (U : LaplaceUniqueness) (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    g 2 x = 1 + ∫ t in x..2, (t-x)*H 2 t := by
  have h2 := g2_left Q U 2 (by norm_num)
  rw [g_one 2 (by norm_num) 2 (by norm_num)] at h2
  have hmass := H2_mass_zero Q U
  have heq : (∫ t in (0:ℝ)..2, (x-t)*H 2 t) = 1 := by
    have hh : (fun t : ℝ => (x-t)*H 2 t) = fun t => (2-t)*H 2 t + (x-2)*H 2 t := by funext t; ring
    rw [hh,intervalIntegral.integral_add (weighted_H2 2 0 2)
      ((int_H2 0 2).const_mul _),intervalIntegral.integral_const_mul,← h2,hmass,mul_zero,add_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (weighted_H2 x 0 x) (weighted_H2 x x 2)] at heq
  rw [g2_left Q U x hx]
  have hneg : (∫ t in x..2, (t-x)*H 2 t) = -(∫ t in x..2, (x-t)*H 2 t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht; ring
  rw [hneg]; linarith

end
end Strauch
