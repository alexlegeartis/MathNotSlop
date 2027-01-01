import TieCriterion
import Stats
import Direction
import Mathlib.Analysis.Calculus.MeanValue
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace BKV
noncomputable section
def HA (q : ℝ×ℝ) : ℝ := 2/Q q.1 q.2-4*q.1^2/(Q q.1 q.2)^2
def HB (q : ℝ×ℝ) : ℝ := 2*q.1/(Q q.1 q.2)^2
def HC (q : ℝ×ℝ) : ℝ := -1/(Q q.1 q.2)^2
def Hsample (d : ℕ→ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  mean (fun i=>L2 (h*(d i)^2)*(d i)^4) n
def powMean (d : ℕ→ℝ) (n j : ℕ) : ℝ := mean (fun i => (d i)^j) n
lemma L2_lipschitz {z : ℝ} (hz : 0≤z) : |L2 z-L2 0|≤6*z := by
  have H := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=z) (f:=L2)
    (fun x hx=> (L2_deriv hx.1).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact (L_bounds hx.1).2.2)
    z ⟨hz,le_rfl⟩
  simpa [Real.norm_eq_abs] using H
lemma Hsample_bound (d : ℕ→ℝ) {n : ℕ} (hn : 0<n) {h : ℝ} (hh : 0≤h) :
    |Hsample d n h+powMean d n 4/90|≤6*h*powMean d n 6 := by
  unfold Hsample powMean mean
  have H (i : ℕ) :
      |L2 (h*(d i)^2)*(d i)^4+(d i)^4/90|≤6*h*(d i)^6 := by
    have H := L2_lipschitz (mul_nonneg hh (sq_nonneg (d i)))
    rw [L_initial.2] at H
    have E : L2 (h*(d i)^2)*(d i)^4+(d i)^4/90 =
      (L2 (h*(d i)^2)- -(1/90))*(d i)^4 := by ring
    rw [E,abs_mul,abs_of_nonneg (by positivity : 0≤d i ^ 4)]
    calc
      _ ≤ 6*(h*(d i)^2)*(d i)^4 := mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by ring
  have E : (∑ i∈Finset.range n,L2 (h*(d i)^2)*(d i)^4)/(n:ℝ)+
      ((∑ i∈Finset.range n,(d i)^4)/(n:ℝ))/90 =
      (∑ i∈Finset.range n,(L2 (h*(d i)^2)*(d i)^4+(d i)^4/90))/(n:ℝ) := by
    rw [Finset.sum_add_distrib,←Finset.sum_div]; ring
  rw [E,abs_div,abs_of_nonneg (show (0:ℝ)≤(n:ℝ) from Nat.cast_nonneg _),←mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>H i)) (Nat.cast_nonneg _)
lemma Hsample_zero (d : ℕ→ℝ) (n : ℕ) : Hsample d n 0= -powMean d n 4/90 := by
  simp only [Hsample,powMean,mean,zero_mul,L_initial.2,←Finset.mul_sum]
  ring
lemma avgD2_eq (d : ℕ→ℝ) {n : ℕ} (hn : 0<n) (q : ℝ×ℝ) (v w : ℝ) :
    avgD2 d n q v w=HA q*v^2+2*HB q*v*w+(HC q+Hsample d n q.2)*w^2 := by
  have E (i : ℕ) : D2 q.1 q.2 (d i) v w =
      HA q*v^2+2*HB q*v*w+HC q*w^2+L2 (q.2*(d i)^2)*(d i)^4*w^2 := by
    unfold D2 HA HB HC qprime
    rw [div_pow]; ring
  unfold avgD2
  simp_rw [E,Finset.sum_add_distrib,←Finset.sum_mul]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Hsample,mean]
  field_simp [Nat.cast_ne_zero.mpr hn.ne'] <;> ring
lemma HA_truth {g : ℝ} (hg : 0<g) : HA (g,0) = -2/g^2 := by
  simp [HA,Q]; field_simp [hg.ne'] <;> ring
lemma HB_truth {g : ℝ} (hg : 0<g) : HB (g,0) = 2/g^3 := by
  simp [HB,Q]; field_simp [hg.ne'] <;> ring
lemma HC_truth (g : ℝ) : HC (g,0) = -1/g^4 := by unfold HC Q; rw [sub_zero,←pow_mul]
lemma local_coeff_near {g : ℝ} (hg : 0<g) :
    ∃ e>0, ∀ q : ℝ×ℝ, dist q (g,0)<e →
      0<q.1 ∧ 0<Q q.1 q.2 ∧
      |HA q- -2/g^2|<margin g/4 ∧ |HB q-2/g^3|<margin g/4 ∧
      |HC q- -1/g^4|<margin g/12 := by
  have hQ : Continuous (fun q : ℝ×ℝ=>Q q.1 q.2) := by unfold Q; fun_prop
  have hn : Q g 0≠0 := by unfold Q; rw [sub_zero]; exact pow_ne_zero _ hg.ne'
  have hA : ContinuousAt HA (g,0) := by
    unfold HA
    exact (continuousAt_const.div hQ.continuousAt hn).sub
      ((continuousAt_const.mul (continuous_fst.continuousAt.pow 2)).div (hQ.continuousAt.pow 2) (pow_ne_zero _ hn))
  have hB : ContinuousAt HB (g,0) :=
    (continuousAt_const.mul continuous_fst.continuousAt).div (hQ.continuousAt.pow 2) (pow_ne_zero _ hn)
  have hC : ContinuousAt HC (g,0) :=
    continuousAt_const.div (hQ.continuousAt.pow 2) (pow_ne_zero _ hn)
  have hP : {q : ℝ×ℝ | 0<q.1} ∈ 𝓝 (g,0) := continuous_fst.continuousAt (Ioi_mem_nhds hg)
  have hQn : {q : ℝ×ℝ | 0<Q q.1 q.2}∈𝓝 (g,0) := hQ.continuousAt (Ioi_mem_nhds (show 0<Q g 0 by unfold Q; rw [sub_zero]; positivity))
  obtain ⟨e,he,he'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hP (inter_mem hQn (inter_mem
      (hA (Metric.ball_mem_nhds _ (show 0<margin g/4 by have := margin_pos hg; positivity)))
      (inter_mem (hB (Metric.ball_mem_nhds _ (show 0<margin g/4 by have := margin_pos hg; positivity)))
        (hC (Metric.ball_mem_nhds _ (show 0<margin g/12 by have := margin_pos hg; positivity)))))))
  refine ⟨e,he,fun q hq=>?_⟩
  have H := he' hq
  simpa [Metric.mem_ball,Real.dist_eq,HA_truth hg,HB_truth hg,HC_truth] using H
lemma local_eventual_curvature {g : ℝ} (hg : 0<g) (d : ℕ→ℝ)
    (h4 : Tendsto (fun n=>powMean d n 4) atTop (𝓝 (120/g^4)))
    (h6 : Tendsto (fun n=>powMean d n 6) atTop (𝓝 (5040/g^6))) :
    ∃ e>0, ∀ᶠ n in atTop, ∀ q : ℝ×ℝ, dist q (g,0)<e → 0≤q.2 →
      q∈localDomain ∧ ∀ v w, avgD2 d n q v w ≤ -(margin g/2)*(v^2+w^2) := by
  obtain ⟨δ,hδ,hnear⟩ := local_coeff_near hg
  let M := 5040/g^6+1
  have hM : 0<M := by unfold M; positivity
  let e := min δ (margin g/(72*M))
  have he : 0<e := lt_min hδ (div_pos (margin_pos hg) (by positivity))
  refine ⟨e,he,?_⟩
  filter_upwards [Metric.tendsto_nhds.1 h4 (90*(margin g/12)) (by have := margin_pos hg; positivity),
    h6.eventually_lt_const (show 5040/g^6<M by unfold M; linarith),eventually_gt_atTop (0:ℕ)] with n H4 H6 hn q hq hh
  obtain ⟨hr,hQ,hA,hB,hC⟩ := hnear q (hq.trans_le (min_le_left _ _))
  refine ⟨⟨hr,hh,sub_pos.mp hQ⟩,fun v w=>?_⟩
  rw [avgD2_eq d hn]
  apply robust_curvature hg hA.le hB.le
  have hqd : q.2<e := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hh] at hq
    exact (le_max_right _ _).trans_lt hq
  have Hbound := Hsample_bound d hn hh
  have Hd : |Hsample d n q.2 + (120/g^4)/90|≤margin g/6 := by
    have hlim : |powMean d n 4/90-(120/g^4)/90|<margin g/12 := by
      rw [Real.dist_eq] at H4
      rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<90)]
      apply (div_lt_iff₀ (by norm_num)).2; linarith
    have ht : 6*q.2*powMean d n 6 ≤ margin g/12 := by
      have hq' := hqd.le.trans (min_le_right _ _)
      calc
        _ ≤ 6*q.2*M := by gcongr
        _ ≤ 6*(margin g/(72*M))*M := by gcongr
        _ = _ := by field_simp [hM.ne'] <;> ring
    have E : Hsample d n q.2+(120/g^4)/90=
        (Hsample d n q.2+powMean d n 4/90)-(powMean d n 4/90-(120/g^4)/90) := by ring
    rw [E]
    exact (abs_sub _ _).trans (by linarith [Hbound.trans ht,hlim.le])
  have E : HC q+Hsample d n q.2- -7/(3*g^4)=
      (HC q- -1/g^4)+(Hsample d n q.2+(120/g^4)/90) := by field_simp [hg.ne'] <;> ring
  rw [E]
  exact (abs_add_le ..).trans (by linarith [hC.le,Hd])
end
end BKV
