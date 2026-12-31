import CounterCompetition
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section

theorem ex_pop_bound (e : Unit) (x : V2) (hx : NN x) : ‖pop exA e x‖≤5 := by
  have h1 := hx 1
  have h0 := hx 0
  have hb : x 1/(1+x 1)≤1 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hc : x 1/(2*(1+x 1))≤1 := (div_le_iff₀ (by linarith)).2 (by linarith)
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤pop exA e x i from mulVec_nn (exA_nn e x hx) hx i)]
  fin_cases i
  · change pop exA e x 0≤5
    rw [ex_pop0]
    linarith [plateauG_bound (x 0)]
  · change pop exA e x 1≤5
    rw [ex_pop1]
    linarith

theorem ex_A2 : A2 detμ exA := by
  refine ⟨norm,fun _=>(1/2:ℝ),fun _=>5,?_,measurable_const,measurable_const,?_,?_,?_,?_⟩
  · exact ⟨continuous_norm.continuousOn,fun t=>⟨t+1,fun x hx hR=>by linarith⟩⟩
  · intro e; norm_num
  · intro e x hx
    linarith [ex_pop_bound e x hx,norm_nonneg x]
  · have hl : Real.log (1/2:ℝ)<0 := Real.log_neg (by norm_num) (by norm_num)
    simp [logPlus,logMinus,lintegral_const]
    have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
    rw [ENNReal.ofReal_of_nonpos (by linarith : -Real.log 2≤0)]
    exact ENNReal.ofReal_pos.mpr hp
  · simp [logPlus,lintegral_const]

theorem ex_Borel : BorelMat exA := by
  have hA : Measurable plateauA := (show Differentiable ℝ plateauA from fun u=>(plateauA_deriv u).differentiableAt).continuous.measurable
  have h1 : Measurable (fun p : Unit×V2=>p.2 1) := (measurable_pi_apply _).comp measurable_snd
  apply measurable_pi_lambda; intro i
  apply measurable_pi_lambda; intro j
  fin_cases i <;> fin_cases j
  · change Measurable (fun p : Unit×V2=>exA p.1 p.2 0 0)
    simp only [ex00]
    exact hA.comp ((measurable_pi_apply (0:Fin 2)).comp (measurable_snd : Measurable (Prod.snd : Unit×V2→V2)))
  · change Measurable (fun p : Unit×V2=>exA p.1 p.2 0 1)
    simp only [ex01]
    exact measurable_const.div (measurable_const.add h1)
  · change Measurable (fun p : Unit×V2=>exA p.1 p.2 1 0)
    simpa only [ex10] using (measurable_const : Measurable (fun _ : Unit×V2=>(0:ℝ)))
  · change Measurable (fun p : Unit×V2=>exA p.1 p.2 1 1)
    simp only [ex11]
    exact measurable_const.div (measurable_const.mul (measurable_const.add h1))

theorem ex_smooth (e : Unit) : ContDiffOn ℝ 2 (pop exA e) (cone (ι:=Fin 2)) := by
  apply contDiffOn_pi.mpr
  intro i x hx
  have h1 : 0≤x 1 := hx 1
  have h0 : ContDiffAt ℝ 2 (fun y : V2=>y 0) x := (contDiff_apply ℝ ℝ (0:Fin 2)).contDiffAt
  have h1' : ContDiffAt ℝ 2 (fun y : V2=>y 1) x := (contDiff_apply ℝ ℝ (1:Fin 2)).contDiffAt
  have hc1 : ContDiffAt ℝ 2 (fun y : V2 => (1:ℝ)+y 1) x := contDiffAt_const.add h1'
  have hc2 : ContDiffAt ℝ 2 (fun y : V2 => 2*(1+y 1)) x := contDiffAt_const.mul hc1
  fin_cases i
  · change ContDiffWithinAt ℝ 2 (fun y : V2=>pop exA e y 0) cone x
    have hh : ContDiffAt ℝ 2 (fun y : V2=>plateauG (y 0)+y 1/(1+y 1)) x :=
      ((plateauG_C2.comp (contDiff_apply ℝ ℝ (0:Fin 2))).contDiffAt).add (h1'.div hc1 (by linarith))
    simpa only [ex_pop0] using hh.contDiffWithinAt
  · change ContDiffWithinAt ℝ 2 (fun y : V2=>pop exA e y 1) cone x
    have hh : ContDiffAt ℝ 2 (fun y : V2=>y 1/(2*(1+y 1))) x := h1'.div hc2 (by linarith)
    simpa only [ex_pop1] using hh.contDiffWithinAt

theorem cone_uniqueDiff : UniqueDiffOn ℝ (cone (ι:=Fin 2)) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · let U : Set V2 := ⋂ i : Fin 2,{x | 0<x i}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i=>isOpen_lt continuous_const (continuous_apply i)
    have hUC : U⊆cone := by
      intro x hx i
      exact le_of_lt (mem_iInter.mp hx i)
    have hUi : U⊆interior (cone (ι:=Fin 2)) := interior_maximal hUC hU
    exact ⟨fun _=>1,hUi (by simp [U])⟩

theorem ex_A4Moment_bound (e : Unit) : A4Moment exA e<⊤ := by
  let C : Set V2 := Metric.closedBall 0 1 ∩ cone
  have hC : IsCompact C := (isCompact_closedBall _ _).inter_right cone_closed
  let F : V2→ℝ := fun x=>‖pop exA e x‖+‖fderivWithin ℝ (pop exA e) cone x‖+‖iteratedFDerivWithin ℝ 2 (pop exA e) cone x‖
  have hc : ContinuousOn F cone :=
    (((ex_smooth e).continuousOn.norm).add (((ex_smooth e).continuousOn_fderivWithin cone_uniqueDiff (by norm_num)).norm)).add
      (((ex_smooth e).continuousOn_iteratedFDerivWithin (by norm_num) cone_uniqueDiff).norm)
  obtain ⟨L,hL⟩ := hC.exists_bound_of_continuousOn (hc.mono inter_subset_right)
  have hL' : ∀ x∈C,F x≤max 1 L := by
    intro x hx
    exact (le_abs_self _).trans ((hL x hx).trans (le_max_right _ _))
  have hM : A4Moment exA e≤ENNReal.ofReal (Real.log (max 1 L)) := by
    unfold A4Moment
    apply iSup_le
    intro x
    have hx : (x:V2)∈C := ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using x.property.2,x.property.1⟩
    change logPlus (F x)≤_
    have hF : 0≤F x := by dsimp [F]; positivity
    unfold logPlus
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : F x=0
    · rw [hz,Real.log_zero]; exact Real.log_nonneg (le_max_left _ _)
    · exact Real.log_le_log (lt_of_le_of_ne hF (Ne.symm hz)) (hL' x hx)
  exact lt_of_le_of_lt hM ENNReal.ofReal_lt_top

theorem ex_A4 : A4 detμ exA := by
  refine ⟨ex_Borel,ex_smooth,?_⟩
  have he : (fun e : Unit=>A4Moment exA e)=(fun _=>A4Moment exA ()) := by funext e; cases e; rfl
  rw [he,lintegral_const]
  simpa using ex_A4Moment_bound ()

theorem counterexample_all :
    MeasurePreserving detT detμ detμ ∧ ErgodicOn detμ detT ∧
    (∀e x,NN x→MNN (exA e x)) ∧ A2 detμ exA ∧ A4 detμ exA ∧ A5 exA ∧ A6 exA ∧
    ¬A3 detμ detT exA ∧ critGrowth detμ detT (fun ω=>exA ω 0) ∧
    ¬TendstoInMeasure detμ (fun n : ℕ=>fun ω=>traj detT exA n ω (fun _=>1)) atTop 0 :=
  ⟨detT_preserving,detT_ergodic,exA_nn,ex_A2,ex_A4,ex_A5,ex_A6,ex_not_primitive,ex_growth,ex_not_extinct⟩
end
end BS
