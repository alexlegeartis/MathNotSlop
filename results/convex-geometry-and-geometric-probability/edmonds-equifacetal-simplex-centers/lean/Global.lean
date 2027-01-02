import Degenerate
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
open Filter Set Finset Function
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
lemma dist_sq_le_total (v : I→V) (i j : I) : dist (v i) (v j)^2≤total v := by
  unfold total
  exact (single_le_sum (f:=fun a=>dist (v i) (v a)^2) (fun _ _=>sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun a=>∑ b,dist (v a) (v b)^2) (fun _ _=>sum_nonneg fun _ _=>sq_nonneg _) (mem_univ i))
lemma total_distinct {v : I→V} (h : ∃ i j,v i≠v j) : 0<total v := by
  obtain ⟨i,j,hij⟩ := h
  exact (sq_pos_of_pos (dist_pos.mpr hij)).trans_le (dist_sq_le_total v i j)
lemma W_le_one (v : I→V) (i j : I) : W v i j≤1 := by
  unfold W
  by_cases h : total v=0
  · simp [h]
  exact (div_le_one (lt_of_le_of_ne (total_nonneg v) (fun e=>h e.symm))).mpr (dist_sq_le_total v i j)
lemma feat_continuous (i : I) : Continuous (fun W : WMat I=>feat W (base I) i) := by
  apply continuous_pi
  intro a
  unfold feat
  apply continuous_finsetProd
  intro σ _
  apply Continuous.const_add
  unfold enc
  apply continuous_finsetSum
  intro k _
  unfold wvec
  exact ((continuous_apply _).comp (continuous_apply _)).mul_const _
lemma tag_cont_at {v : I→V} (h : ∃ i j,v i≠v j) (i : I) : ContinuousAt (fun v:I→V=>tag v i) v := by
  have H : ContinuousAt (W (I:=I) (V:=V)) v := by
    refine continuousAt_pi.mpr fun i=>continuousAt_pi.mpr fun j=>?_
    unfold W
    exact (by fun_prop : ContinuousAt (fun v:I→V=>dist (v i) (v j)^2) v).div total_cont.continuousAt (total_distinct h).ne'
  exact (feat_continuous i).continuousAt.comp H
lemma wt_global_bound (v : I→V) (a : Test I) (i : I) : |wt v a i|≤1 := by
  unfold wt
  rw [abs_of_pos (div_pos (posWt_pos v a i) (denWt_pos v a))]
  apply (div_le_one (denWt_pos v a)).mpr
  unfold denWt
  exact single_le_sum (fun j _=>(posWt_pos v a j).le) (mem_univ i)
lemma wt_cont_at (a : Test I) {v : I→V} (h : ∃ i j,v i≠v j) (i : I) :
    ContinuousAt (fun v:I→V=>wt v a i) v := by
  have H (j : I) : ContinuousAt (fun v:I→V=>posWt v a j) v :=
    ((continuous_apply a).continuousAt.comp (tag_cont_at h j)).const_add 1
  unfold wt
  exact (H i).div (tendsto_finsetSum _ fun i _=>H i) (denWt_pos v a).ne'
theorem testCenter_global (a : Test I) : Continuous (testCenter (V:=V) a) :=
  comb_global (fun v i=>wt v a i) (fun v=>wt_sum v a) 1 (fun v i=>wt_global_bound v a i)
    (fun _ h i=>wt_cont_at a h i)
theorem family_global (a : Option (Test I)) : Continuous (family (V:=V) a) := by
  cases a with
  | none => unfold family bary comb; fun_prop
  | some a => exact testCenter_global a
lemma q_bound {q : (Test I→ℝ)→ℝ} (hq : Continuous q) :
    ∃ B : ℝ, 0≤B ∧ ∀ (v : I→V) (i : I), |q (tag v i)|≤B := by
  let K := Icc (0:WMat I) 1
  have hK : IsCompact K := isCompact_Icc
  have hW (v : I→V) : W v∈K := ⟨fun i j=>W_nonneg v i j,fun i j=>W_le_one v i j⟩
  have HB (i : I) : ∃ B : ℝ,0≤B ∧ ∀ v:I→V,|q (tag v i)|≤B := by
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hq.comp (feat_continuous i)).continuousOn
    refine ⟨max B 0,le_max_right _ _,fun v=>?_⟩
    have H : |q (tag v i)|≤B := by simpa only [Real.norm_eq_abs,Function.comp_apply,tag] using hB (W v) (hW v)
    exact H.trans (le_max_left _ _)
  choose B hB using HB
  refine ⟨∑ i,B i,sum_nonneg fun i _=>(hB i).1,fun v i=>?_⟩
  exact ((hB i).2 v).trans (single_le_sum (fun j _=>(hB j).1) (mem_univ i))
lemma qWt_bdd {q : (Test I→ℝ)→ℝ} (hq : Continuous q) :
    ∃ B : ℝ,∀ v:I→V,∀ i,|qWt q v i|≤B := by
  obtain ⟨B,hB,h⟩ := q_bound (V:=V) hq
  let c := (Fintype.card I:ℝ)
  have hc : 0<c := card_pos_real
  have hc1 : 1≤c := by
    change (1:ℝ)≤(Fintype.card I:ℝ)
    exact_mod_cast (show 1≤Fintype.card I from Fintype.card_pos)
  have hc2 : c⁻¹≤1 := inv_le_one_of_one_le₀ hc1
  refine ⟨1+2*B,fun v i=>?_⟩
  have Hsum : (∑ j, |q (tag v j)|)≤c*B := by
    have E := sum_le_sum (s:=Finset.univ) (fun j _=>h v j)
    simpa [c] using E
  have H : |∑ j,q (tag v j)|≤c*B := (abs_sum_le_sum_abs _ _).trans Hsum
  have H' := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hc.le)
  rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at H'
  unfold qWt gw
  change |c⁻¹+q (tag v i)-c⁻¹*(∑ j,q (tag v j))|≤1+2*B
  have E : |c⁻¹+q (tag v i)-c⁻¹*(∑ j,q (tag v j))|≤|c⁻¹+q (tag v i)|+|c⁻¹*(∑ j,q (tag v j))| := by
    simpa [sub_eq_add_neg,abs_neg] using abs_add_le (c⁻¹+q (tag v i)) (-(c⁻¹*(∑ j,q (tag v j))))
  have F := abs_add_le c⁻¹ (q (tag v i))
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hc.le)] at E
  rw [abs_of_nonneg (inv_nonneg.mpr hc.le)] at F
  linarith only [E,F,h v i,H',hc2]
lemma qWt_cont_at {q : (Test I→ℝ)→ℝ} (hq : Continuous q) {v : I→V}
    (h : ∃ i j,v i≠v j) (i : I) : ContinuousAt (fun v:I→V=>qWt q v i) v := by
  unfold qWt
  exact ((hq.continuousAt.comp (tag_cont_at h i)).const_add _).sub
    ((tendsto_finsetSum _ fun j _=>hq.continuousAt.comp (tag_cont_at h j)).const_mul _)
theorem qCenter_global {q : (Test I→ℝ)→ℝ} (hq : Continuous q) : Continuous (qCenter (V:=V) q) := by
  obtain ⟨B,hB⟩ := qWt_bdd (V:=V) hq
  exact comb_global (qWt q) (qWt_sum q) B hB (fun _ h i=>qWt_cont_at hq h i)
end
end Edmonds
