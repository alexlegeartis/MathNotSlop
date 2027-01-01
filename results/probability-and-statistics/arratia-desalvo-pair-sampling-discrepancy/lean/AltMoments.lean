import JointEdge
import Pairs
import TimeLaw

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators
namespace PairSampling

def edgeIndicator (B:Set ℕ) (i j:ℕ) : Omega→ℝ := (edgeEvent B i j).indicator (fun _=>1)
def countEdges (B:Set ℕ) (m:ℕ) (ω:Omega) : ℝ := ∑ i:Fin m,∑ j:Fin m,edgeIndicator B i.val j.val ω
lemma edgeInd_meas (B:Set ℕ) (i j:ℕ) : Measurable (edgeIndicator B i j):=measurable_const.indicator (edge_meas B i j)
lemma edgeInd_nonneg (B:Set ℕ) (i j:ℕ) (ω:Omega) : 0≤edgeIndicator B i j ω:=by by_cases H:ω∈edgeEvent B i j <;> simp [edgeIndicator,H]
lemma edgeInd_le_one (B:Set ℕ) (i j:ℕ) (ω:Omega) : edgeIndicator B i j ω≤1:=by by_cases H:ω∈edgeEvent B i j <;> simp [edgeIndicator,H]
lemma edgeInd_int (P:SamplingLaw) [IsProbabilityMeasure P] (B:Set ℕ) (i j:ℕ) : Integrable (edgeIndicator B i j) P :=
  (integrable_const (1:ℝ)).indicator (edge_meas B i j)
lemma edgeInt (P:SamplingLaw) [IsProbabilityMeasure P] (B:Set ℕ) (i j:ℕ) :
    ∫ ω,edgeIndicator B i j ω ∂P = P.real (edgeEvent B i j) := by
  rw [edgeIndicator,integral_indicator (edge_meas B i j),integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one]
lemma edgeProd_eq (B:Set ℕ) (i j k l:ℕ) : (fun ω=>edgeIndicator B i j ω*edgeIndicator B k l ω) = (edgeEvent B i j∩edgeEvent B k l).indicator (fun _=>1) := by
  funext ω; by_cases h:ω∈edgeEvent B i j <;> by_cases h':ω∈edgeEvent B k l <;> simp [edgeIndicator,h,h']
lemma edgeProd_int (P:SamplingLaw) [IsProbabilityMeasure P] (B:Set ℕ) (i j k l:ℕ) :
    Integrable (fun ω=>edgeIndicator B i j ω*edgeIndicator B k l ω) P := by
  rw [edgeProd_eq]; exact (integrable_const (1:ℝ)).indicator ((edge_meas B i j).inter (edge_meas B k l))
lemma edgeProdInt (P:SamplingLaw) [IsProbabilityMeasure P] (B:Set ℕ) (i j k l:ℕ) :
    ∫ ω,edgeIndicator B i j ω*edgeIndicator B k l ω ∂P = P.real (edgeEvent B i j∩edgeEvent B k l) := by
  rw [edgeProd_eq,integral_indicator ((edge_meas B i j).inter (edge_meas B k l)),integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one]
lemma count_nonneg (B:Set ℕ) (m:ℕ) (ω:Omega) : 0≤countEdges B m ω := sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>edgeInd_nonneg _ _ _ _))
lemma count_meas (B:Set ℕ) (m:ℕ) : Measurable (countEdges B m) := by
  unfold countEdges; exact Finset.measurable_fun_sum _ (fun i _=>Finset.measurable_fun_sum _ (fun j _=>edgeInd_meas _ _ _))
lemma count_le (B:Set ℕ) (m:ℕ) (ω:Omega) : countEdges B m ω≤(m:ℝ)^2 := by
  unfold countEdges
  calc
    _≤∑ _i:Fin m,∑ _j:Fin m,(1:ℝ):=by apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; exact edgeInd_le_one B i j ω
    _=_:=by simp [pow_two]
lemma count_int (P:SamplingLaw) [IsProbabilityMeasure P] (B:Set ℕ) (m:ℕ) : Integrable (countEdges B m) P := by
  apply (integrable_const ((m:ℝ)^2)).mono' (count_meas B m).aestronglyMeasurable
  exact Eventually.of_forall (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (count_nonneg _ _ _)]; exact count_le _ _ _)
lemma count_sq_int (P:SamplingLaw) [IsProbabilityMeasure P] (B:Set ℕ) (m:ℕ) : Integrable (fun ω=>countEdges B m ω^2) P := by
  apply (integrable_const ((m:ℝ)^4)).mono' ((count_meas B m).pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall (fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; nlinarith [mul_nonneg (count_nonneg B m ω) (sub_nonneg.mpr (count_le B m ω)),sq_nonneg (countEdges B m ω-(m:ℝ)^2)])
lemma count_pos_block (B:Set ℕ) (m:ℕ) : {ω|0<countEdges B m ω}=blockEvent B m := by
  ext ω; simp only [mem_setOf_eq,blockEvent]
  constructor
  · intro H
    by_contra! h
    have Hzero:countEdges B m ω=0:=by
      unfold countEdges; apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _
      have hn:ω∉edgeEvent B i.val j.val:=h _ i.isLt _ j.isLt
      simp [edgeIndicator,hn]
    linarith
  · rintro ⟨i,hi,j,hj,H⟩
    let i':Fin m:=⟨i,hi⟩; let j':Fin m:=⟨j,hj⟩
    have he:edgeIndicator B i'.val j'.val ω=1:=by simp [edgeIndicator,i',j',H]
    have H1 := single_le_sum (f:=fun k:Fin m=>edgeIndicator B i'.val k.val ω) (fun k _=>edgeInd_nonneg _ _ _ _) (mem_univ j')
    have H2 := single_le_sum (f:=fun l:Fin m=>∑ k:Fin m,edgeIndicator B l.val k.val ω) (fun l _=>sum_nonneg (fun k _=>edgeInd_nonneg _ _ _ _)) (mem_univ i')
    rw [he] at H1; exact zero_lt_one.trans_le (H1.trans H2)
lemma block_one_le_count (B:Set ℕ) (m:ℕ) (ω:Omega) : (blockEvent B m).indicator (fun _=>1) ω≤countEdges B m ω := by
  by_cases H:ω∈blockEvent B m
  · obtain ⟨i,hi,j,hj,H⟩:=H
    let i':Fin m:=⟨i,hi⟩; let j':Fin m:=⟨j,hj⟩
    have he:edgeIndicator B i'.val j'.val ω=1:=by simp [edgeIndicator,i',j',H]
    have H1 := single_le_sum (f:=fun k:Fin m=>edgeIndicator B i'.val k.val ω) (fun k _=>edgeInd_nonneg _ _ _ _) (mem_univ j')
    have H2 := single_le_sum (f:=fun l:Fin m=>∑ k:Fin m,edgeIndicator B l.val k.val ω) (fun l _=>sum_nonneg (fun k _=>edgeInd_nonneg _ _ _ _)) (mem_univ i')
    rw [he] at H1
    rw [indicator_of_mem (show ω∈blockEvent B m from ⟨i,hi,j,hj,H⟩)]; exact H1.trans H2
  · rw [indicator_of_notMem H]; exact count_nonneg _ _ _
lemma block_prob_le_mean (P:SamplingLaw) [IsProbabilityMeasure P] (B:Set ℕ) (m:ℕ) : P.real (blockEvent B m)≤∫ ω,countEdges B m ω ∂P := by
  have H := integral_mono ((integrable_const (1:ℝ)).indicator (block_meas B m)) (count_int P B m) (block_one_le_count B m)
  rw [integral_indicator (block_meas B m),integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at H; exact H

lemma count_mean {p:Dist} {P:SamplingLaw} [IsProbabilityMeasure P] (h:IID p P) (B:Set ℕ) (m:ℕ) :
    ∫ ω,countEdges B m ω ∂P = (m:ℝ)^2*mass (fun x=>p.p x^2) B := by
  unfold countEdges
  have H1 (i:Fin m) : (∫ ω, ∑ j:Fin m,edgeIndicator B i.val j.val ω ∂P)=∑ j:Fin m,P.real (edgeEvent B i.val j.val):=by
    rw [integral_finsetSum _ (fun j _=>edgeInd_int P B i.val j.val)]
    simp_rw [edgeInt]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>edgeInd_int P B i.val j.val))]
  simp_rw [H1,edgeMass h]
  simp [pow_two]; ring
lemma count_square_eq (B:Set ℕ) (m:ℕ) (ω:Omega) : countEdges B m ω^2 =
    ∑ i:Fin m,∑ j:Fin m,∑ k:Fin m,∑ l:Fin m,edgeIndicator B i.val j.val ω*edgeIndicator B k.val l.val ω := by
  unfold countEdges; simp_rw [pow_two,sum_mul,mul_sum]
lemma count_second {p:Dist} {P:SamplingLaw} [IsProbabilityMeasure P] (h:IID p P) (B:Set ℕ) (m:ℕ) :
    ∫ ω,countEdges B m ω^2 ∂P = (m:ℝ)^2*mass (fun x=>p.p x^2) B+
      2*(m:ℝ)^2*((m:ℝ)-1)*mass (fun x=>p.p x^3) B+
      (m:ℝ)^2*((m:ℝ)-1)^2*(mass (fun x=>p.p x^2) B)^2 := by
  have H1 (i j k:Fin m) : (∫ ω,∑ l:Fin m,edgeIndicator B i.val j.val ω*edgeIndicator B k.val l.val ω ∂P) =
      ∑ l:Fin m,P.real (edgeEvent B i.val j.val∩edgeEvent B k.val l.val):=by
    rw [integral_finsetSum _ (fun l _=>edgeProd_int P B i.val j.val k.val l.val)]; simp_rw [edgeProdInt]
  have H2 (i j:Fin m) : (∫ ω,∑ k:Fin m,∑ l:Fin m,edgeIndicator B i.val j.val ω*edgeIndicator B k.val l.val ω ∂P)=
      ∑ k:Fin m,∑ l:Fin m,P.real (edgeEvent B i.val j.val∩edgeEvent B k.val l.val):=by
    rw [integral_finsetSum _ (fun k _=>integrable_finsetSum _ (fun l _=>edgeProd_int P B i.val j.val k.val l.val))]; simp_rw [H1]
  have H3 (i:Fin m) : (∫ ω,∑ j:Fin m,∑ k:Fin m,∑ l:Fin m,edgeIndicator B i.val j.val ω*edgeIndicator B k.val l.val ω ∂P)=
      ∑ j:Fin m,∑ k:Fin m,∑ l:Fin m,P.real (edgeEvent B i.val j.val∩edgeEvent B k.val l.val):=by
    rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>integrable_finsetSum _ (fun l _=>edgeProd_int P B i.val j.val k.val l.val)))]; simp_rw [H2]
  simp_rw [count_square_eq]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>integrable_finsetSum _ (fun l _=>edgeProd_int P B i.val j.val k.val l.val))))]
  simp_rw [H3,jointEdge h,Fin.val_inj]
  exact AlternatingBound.pairSum _ _ _
end PairSampling
