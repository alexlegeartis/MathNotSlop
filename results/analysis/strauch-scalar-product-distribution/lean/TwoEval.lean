import Two

open MeasureTheory Set Filter Real
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def formula2 (D : ℝ→ℝ) (y : ℝ) :=
  7/4+y-7/4*y^2+(3/2*y^2+y)*log y -
    (1+y)^2*(π^2/12 + log y*log (1+y) + D y)

theorem g2_integral (Q : DirichletIntegral) (U : LaplaceUniqueness)
    (D : ℝ→ℝ) (P : DilogFacts D) (y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    g 2 (1+y) = 1 + ∫ z in y..1, (z-y)^2*log z/(1+z) := by
  let x := 1+y
  have hx : 1 < x := by dsimp [x]; linarith
  have hx2 : x ≤ 2 := by dsimp [x]; linarith
  let A := fun t : ℝ => (t-x)*H 2 t
  let C := fun t : ℝ => (t-x)^2*log (t-1)/t
  let V := fun t : ℝ => (t-x)^2*(B2 D 1-B2 D (t-1))
  have hD (t : ℝ) (ht : 1 < t) :
      HasDerivAt (fun t => B2 D (t-1)) (log (t-1)/t) t := by
    have hh := (B2_deriv D P (t-1) (by linarith)).comp t ((hasDerivAt_id' t).sub_const 1)
    convert hh using 1 <;> try rfl
    all_goals simp only [Function.comp_apply,one_mul,mul_one,show 1+(t-1)=t by ring]
  have hV (t : ℝ) (ht : t ∈ Icc x 2) : HasDerivAt V (A t-C t) t := by
    have ht1 : 1 < t := hx.trans_le ht.1
    have hform := H2_B2 D P (t-1) (by linarith) (by linarith [ht.2])
    rw [show 1+(t-1)=t by ring] at hform
    have hh := (((hasDerivAt_id' t).sub_const x).pow 2).mul
      ((hasDerivAt_const t (B2 D 1)).sub (hD t ht1))
    have heq : A t-C t = (2*(t-x)*1)*(B2 D 1-B2 D (t-1)) +
        (t-x)^2*(0-log (t-1)/t) := by
      unfold A C
      rw [hform]
      ring
    rw [heq]
    convert hh using 1 <;> try rfl
    all_goals simp [V]
    all_goals ring
  have hiA : IntervalIntegrable A volume x 2 :=
    (int_H2 x 2).continuousOn_mul (continuous_id.sub continuous_const).continuousOn
  have hiC : IntervalIntegrable C volume x 2 := by
    apply ContinuousOn.intervalIntegrable
    have hpos : ∀ t ∈ uIcc x 2, 1 < t := by
      intro t ht; rw [uIcc_of_le hx2] at ht; exact hx.trans_le ht.1
    have hh : ContinuousOn (fun t : ℝ => log (t-1)) (uIcc x 2) := by
      apply continuousOn_log.comp (continuous_id.sub continuous_const).continuousOn
      intro t ht; exact (by have h := hpos t ht; linarith : 0 < t-1).ne'
    exact ((by fun_prop : ContinuousOn (fun t : ℝ => (t-x)^2) (uIcc x 2)).mul hh).div
      continuous_id.continuousOn (fun t ht => by have h := hpos t ht; linarith)
  have heq : (∫ t in x..2, A t - C t) = 0 := by
    have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hV t (by rwa [uIcc_of_le hx2] at ht)) (hiA.sub hiC)
    norm_num [V] at hv
    exact hv
  rw [intervalIntegral.integral_sub hiA hiC,sub_eq_zero] at heq
  have hshift : (∫ t in x..2, C t) = ∫ z in y..1, (z-y)^2*log z/(1+z) := by
    have hh := intervalIntegral.integral_comp_sub_right (fun z : ℝ => (z-y)^2*log z/(1+z))
      (a:=x) (b:=2) 1
    rw [show x-1=y by dsimp [x]; ring,show (2:ℝ)-1=1 by norm_num] at hh
    rw [← hh]
    apply intervalIntegral.integral_congr
    intro t ht
    change C t = (t-1-y)^2*log (t-1)/(1+(t-1))
    unfold C x
    ring
  rw [g2_right Q U x (by linarith) hx2]
  change 1 + (∫ t in x..2, A t) = _
  rw [heq,hshift]

theorem g2_formula_pos (Q : DirichletIntegral) (U : LaplaceUniqueness)
    (D : ℝ→ℝ) (P : DilogFacts D) (y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    g 2 (1+y) = formula2 D y := by
  rw [g2_integral Q U D P y hy hy1]
  have hd : ∀ z ∈ uIcc y 1, HasDerivAt (prim2 D y) ((z-y)^2*log z/(1+z)) z := by
    intro z hz
    rw [uIcc_of_le hy1] at hz
    exact primitive2 D y z (hy.trans_le hz.1) (P.deriv z (hy.trans_le hz.1))
  have hi : IntervalIntegrable (fun z => (z-y)^2*log z/(1+z)) volume y 1 := by
    apply ContinuousOn.intervalIntegrable
    have hl := continuousOn_log.mono (show uIcc y 1 ⊆ {0}ᶜ by
      intro z hz; rw [uIcc_of_le hy1] at hz; exact (hy.trans_le hz.1).ne')
    exact ((by fun_prop : ContinuousOn (fun z : ℝ => (z-y)^2) (uIcc y 1)).mul hl).div
      (by fun_prop) (fun z hz => by rw [uIcc_of_le hy1] at hz; linarith [hz.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  exact eval2 D y P.one

theorem formula2_lim (D : ℝ→ℝ) (P : DilogFacts D) :
    Tendsto (formula2 D) (𝓝[>] 0) (𝓝 (7/4-π^2/12)) := by
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hyl : Tendsto (fun y : ℝ => y*log y) (𝓝[>] 0) (𝓝 0) := by
    have hh := (Real.continuous_mul_log.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using hh
  have hyl2 := hy.mul hyl
  have hlogs : Tendsto (fun y : ℝ => (3/2:ℝ)*(y*(y*log y)) + y*log y) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hyl2.const_mul (3/2:ℝ)).add hyl
  have hpoly : Tendsto (fun y : ℝ => (7/4:ℝ)+y-(7/4:ℝ)*y^2) (𝓝[>] 0) (𝓝 (7/4)) := by
    simpa using (hy.const_add (7/4:ℝ)).sub ((hy.pow 2).const_mul (7/4:ℝ))
  have hD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have hh := P.cont0.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa [P.zero] using hh
  have hrest := ((hy.const_add (1:ℝ)).pow 2).mul ((logpair_zero.const_add (π^2/12)).add hD)
  have hh := (hpoly.add hlogs).sub hrest
  have heq : formula2 D = fun y : ℝ =>
      ((7/4:ℝ)+y-7/4*y^2)+(3/2*(y*(y*log y))+y*log y) -
        (1+y)^2*(π^2/12 + log y*log (1+y) + D y) := by
    funext y; unfold formula2; ring
  rw [heq]
  simpa using hh

theorem g2_at_one (Q : DirichletIntegral) (U : LaplaceUniqueness) (D : ℝ→ℝ) (P : DilogFacts D) :
    g 2 1 = 7/4-π^2/12 := by
  have h1 : Tendsto (fun y : ℝ => g 2 (1+y)) (𝓝[>] 0) (𝓝 (g 2 1)) := by
    have hc : Continuous (fun y : ℝ => g 2 (1+y)) :=
      (g_cont Q 2 (by norm_num)).comp (continuous_const.add continuous_id)
    have hh := (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using hh
  have heq : (fun y : ℝ => g 2 (1+y)) =ᶠ[𝓝[>] 0] formula2 D := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with y hy hy1
    exact g2_formula_pos Q U D P y hy (show y ≤ 1 from hy1.le)
  exact tendsto_nhds_unique h1 ((formula2_lim D P).congr' heq.symm)

end
end Strauch
