import ModelBridge
import Exhaustion
import Prefix

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal Topology
namespace Lauritzen

def totalExact (y:ℕ) : Set Omega := ⋂ j:ℕ,totalEvent (y+1+j) y
lemma totalExact_measurable (y:ℕ) : MeasurableSet (totalExact y) :=
  MeasurableSet.iInter (fun _=>totalEvent_measurable _ _)
lemma total_step (n:ℕ) (ω:Omega) : total (n+1) ω=total n ω+(n+1)*ω n := by
  unfold total; rw [sum_range_succ]
lemma totalEvent_step {y n:ℕ} (hy:y≤n) : totalEvent (n+1) y ⊆ totalEvent n y := by
  intro ω h
  change total (n+1) ω=y at h
  change total n ω=y
  rw [total_step] at h
  by_cases H:ω n=0
  · simpa [H] using h
  · have Hpos : 0<ω n:=Nat.pos_of_ne_zero H
    have Hle := Nat.le_mul_of_pos_right (n+1) Hpos
    omega
lemma totalEvent_nested {y a b:ℕ} (ha:y≤a) (hab:a≤b) : totalEvent b y ⊆ totalEvent a y := by
  induction b,hab using Nat.le_induction with
  | base => exact Subset.rfl
  | succ b hab ih => exact (totalEvent_step (ha.trans hab)).trans ih
lemma totalExact_eq {y m:ℕ} (hm:y+1≤m) : totalExact y=⋂ j:ℕ,totalEvent (m+j) y := by
  ext ω; simp only [totalExact,mem_iInter]
  constructor
  · intro H j
    have he : m+j=y+1+(m+j-(y+1)):=by omega
    rw [he]; exact H _
  · intro H j
    exact totalEvent_nested (by omega : y≤y+1+j) (by omega : y+1+j≤m+j) (H j)
lemma totalExact_limit {P:Law} (hP:P univ=1) {y m:ℕ} (hm:y+1≤m)
    {B:Set Omega} (hB:MeasurableSet B) :
    Tendsto (fun j:ℕ=>P.real (B∩totalEvent (m+j) y)) atTop (𝓝 (P.real (B∩totalExact y))) := by
  letI : IsProbabilityMeasure P := ⟨hP⟩
  have he : B∩totalExact y=⋂ j:ℕ,B∩totalEvent (m+j) y := by
    rw [totalExact_eq hm]; ext ω; simp only [mem_inter_iff,mem_iInter]
    exact ⟨fun H j=>⟨H.1,H.2 j⟩,fun H=>⟨(H 0).1,fun j=>(H j).2⟩⟩
  have H := tendsto_measure_iInter_atTop (μ:=P)
    (s:=fun j:ℕ=>B∩totalEvent (m+j) y)
    (fun j=>(hB.inter (totalEvent_measurable _ _)).nullMeasurableSet)
    (fun a b hab=>Set.inter_subset_inter Subset.rfl (totalEvent_nested (by omega) (by omega)))
    ⟨0,measure_ne_top P _⟩
  rw [←he] at H
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp H
lemma coeff_lower {y n:ℕ} (hn:0<n) : (y.factorial:ℝ)⁻¹≤coeff 0 n y := by
  let z:=y::List.replicate (n-1) 0
  have hz : z∈fiber 0 n y := by rw [mem_fiber]; simp [z,stat,stat_replicate_zero]; omega
  have H := single_le_sum (f:=weight) (fun a _ => (weight_pos a).le) hz
  simpa [coeff,z,weight,weight_rep_zero] using H
lemma totalExact_pos {P:Law} {q:ℝ} (hq:0<q) (hq1:q<1) (hP:ProductAt q P) (y:ℕ) :
    0<P.real (totalExact y) := by
  let c:=Real.exp (-(1-q)⁻¹)*q^y*(y.factorial:ℝ)⁻¹
  have hc : 0<c:=by dsimp [c]; positivity
  have hc' (j:ℕ) : c≤P.real (totalEvent (y+1+j) y) := by
    rw [total_mass_product hq hP]
    have hm := moment0_geom hq.le hq1.le (y+1+j)
    have hinv : moment 0 q 0 (y+1+j)≤(1-q)⁻¹:=by
      rw [←one_div]; exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    dsimp [c]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hq.le _)) (coeff_lower (by omega)) (by positivity) (by positivity)
  have HL := totalExact_limit hP.1 (m:=y+1) (y:=y) le_rfl (B:=univ) MeasurableSet.univ
  simp only [Set.univ_inter] at HL
  exact hc.trans_le (ge_of_tendsto HL (Eventually.of_forall hc'))

def conditioned (P:Law) (E:Set Omega) : Law := (P E)⁻¹ • (P.restrict E)
lemma conditioned_prob {P:Law} {E:Set Omega} (hP:P univ=1) (hpos:0<P.real E) :
    conditioned P E univ=1 := by
  letI : IsProbabilityMeasure P := ⟨hP⟩
  have hne : P E≠0:=by intro he; simp [measureReal_def,he] at hpos
  rw [conditioned,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul,ENNReal.inv_mul_cancel hne (measure_ne_top P E)]
lemma conditioned_real (P:Law) (E B:Set Omega) (hB:MeasurableSet B) :
    (conditioned P E).real B = (P.real E)⁻¹*P.real (B∩E) := by
  rw [measureReal_def,conditioned,Measure.smul_apply,Measure.restrict_apply hB,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
  rfl
lemma finite_conditioned {P:Law} {q:ℝ} (hq:0<q) (hq1:q<1) (hP:ProductAt q P) (y:ℕ) :
    FiniteAt y (conditioned P (totalExact y)) := by
  have hp := totalExact_pos hq hq1 hP y
  refine ⟨conditioned_prob hP.1 hp,?_⟩
  intro x
  let m:=max 1 (max y x.length)
  let N:=m+1
  have hN : y+1≤N:=by dsimp [N,m]; omega
  have hL := totalExact_limit hP.1 hN (cyl_measurable x)
  have hR := totalExact_limit hP.1 hN (B:=univ) MeasurableSet.univ
  simp only [Set.univ_inter] at hR
  have hK (j:ℕ) : P.real (cyl x∩totalEvent (N+j) y)=P.real (totalEvent (N+j) y)*kernel m y x := by
    rw [(product_member hq hP).2 _ _ (by dsimp [N]; omega) _ (by dsimp [N,m]; omega)]
    rw [kernel_stable (m:=m) (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [N]; omega) (by dsimp [m]; omega)]
  have he : P.real (cyl x∩totalExact y) = P.real (totalExact y)*kernel m y x :=
    tendsto_nhds_unique (hL.congr (fun _=>hK _)) (hR.mul_const _)
  rw [conditioned_real P _ _ (cyl_measurable x),he]
  change (P.real (totalExact y))⁻¹*(P.real (totalExact y)*kernel m y x)=kernel m y x
  field_simp [hp.ne']
lemma finite_conditional_independence {P Q:Law} {q r:ℝ} (hq:0<q) (hq1:q<1) (hr:0<r) (hr1:r<1)
    (hP:ProductAt q P) (hQ:ProductAt r Q) (y:ℕ) :
    conditioned P (totalExact y)=conditioned Q (totalExact y) := by
  have hp:=finite_conditioned hq hq1 hP y
  have hq:=finite_conditioned hr hr1 hQ y
  exact prefix_unique _ _ hp.1 hq.1 (fun x=>(hp.2 x).trans (hq.2 x).symm)
end Lauritzen
