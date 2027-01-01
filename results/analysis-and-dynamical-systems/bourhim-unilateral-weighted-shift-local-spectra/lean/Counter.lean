import Correction
import ExactNorm
import Radii
import Solution
import Envelope
import PeakBounds
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

namespace Iteration
variable (F : ∀ s : Stage, Correction s)
lemma bound_raw (n : ℕ) : ‖(beta F n:ℂ)*c F n‖≤Real.exp (-5*(n:ℝ)) := by
  by_cases hn : n=0
  · simp [hn]
  let j := idx F n
  have hl : m F j<n := idx_left F (Nat.pos_of_ne_zero hn)
  have hr : n≤m F (j+1) := idx_right F n
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (beta_pos F _).le,c_block F hl hr,beta_block F hl hr]
  by_cases hd : n≤D F j
  · rw [if_pos hd]
    have h := (F (stage F j)).coeff_bound n
    change ‖(Q F j).coeff n‖≤Real.exp (3*(D F j:ℝ)) at h
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have H : (n:ℝ)≤D F j := by exact_mod_cast hd
    linarith
  · have hD : (Q F j).natDegree≤D F j := (F (stage F j)).deg
    rw [if_neg hd,coeff_eq_zero_of_natDegree_lt (hD.trans_lt (lt_of_not_ge hd)),norm_zero,mul_zero]
    positivity

lemma summable_raw : Summable (fun n=>‖(beta F n:ℂ)*c F n‖) := by
  apply Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (bound_raw F)
  simpa only [Real.exp_nat_mul,mul_comm] using
    summable_geometric_of_lt_one (Real.exp_pos (-5)).le (Real.exp_lt_one_iff.mpr (by norm_num : (-5:ℝ)<0))

def X : H := ∑' n, ((beta F n:ℂ)*c F n) • e n
lemma x_coord (n : ℕ) : X F n=(beta F n:ℂ)*c F n := vec_coord (summable_raw F) n
@[simp] lemma x_zero : X F 0=1 := by simp [x_coord]
lemma x_nonzero : X F≠0 := by
  intro h
  have H := congrArg (fun x:H=>x 0) h
  simp only [x_zero,lp.coeFn_zero,Pi.zero_apply] at H
  exact one_ne_zero H
lemma x_coef (n : ℕ) : (weights F).coef (X F) n=c F n := by
  rw [Weights.coef,x_coord,weights_beta]
  have h : (beta F n:ℂ)≠0 := by exact_mod_cast (beta_pos F n).ne'
  field_simp

lemma part_Q {j n : ℕ} (hn : D F j≤n) (hr : n≤m F (j+1)) :
    polyPart (c F) n=Q F j := by
  ext i
  rw [coeff_partial]
  by_cases h : i≤n
  · rw [if_pos h,coeff_Q F hr h]
  · rw [if_neg h,coeff_eq_zero_of_natDegree_lt]
    exact lt_of_le_of_lt ((F (stage F j)).deg.trans hn) (lt_of_not_ge h)
lemma correction_bound {j n : ℕ} (hn : n≤m F (j+1)) (z : ℂ) (hz : z∈K) :
    ‖(polyPart (c F) n).eval z‖≤4*Real.exp (3*(D F j:ℝ)) := by
  have hq := (K_avoids z hz).2
  rw [eval_partial]
  refine (norm_sum_le _ _).trans ?_
  have hpoint (i : ℕ) (hi : i∈range (n+1)) :
      ‖c F i*z^i‖≤Real.exp (3*(D F j:ℝ))*(3/4:ℝ)^i := by
    have H : i≤n := by have := mem_range.mp hi; omega
    rw [norm_mul,norm_pow,coeff_Q F hn H]
    exact mul_le_mul ((F (stage F j)).coeff_bound i) (pow_le_pow_left₀ (norm_nonneg _) hq i) (by positivity) (Real.exp_pos _).le
  refine (sum_le_sum hpoint).trans ?_
  rw [← mul_sum]
  have hsum := geometric_sum_bound (q:=(3/4:ℝ)) (by norm_num) (by norm_num) n
  norm_num at hsum
  calc
    _ ≤ Real.exp (3*(D F j:ℝ))*4 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = _ := by ring

lemma g_bound (n : ℕ) (z : ℂ) (hzK : z∈K) :
    ‖(weights F).formalSol (X F) z n‖≤16*Real.exp (-2*(n:ℝ)) := by
  have hz0 : z≠0 := norm_pos_on_K hzK
  have hnz : 0<‖z‖ := norm_pos_iff.mpr hz0
  have hz1 := (K_avoids z hzK).1
  unfold Weights.formalSol
  have hc : (weights F).coef (X F)=c F := funext (x_coef F)
  rw [hc,norm_neg,norm_div,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg ((weights F).beta_pos _).le,norm_pow,weights_beta]
  have H : beta F n*‖(polyPart (c F) n).eval z‖/‖z‖^(n+1)
      ≤ beta F n*‖(polyPart (c F) n).eval z‖*4^(n+1) := by
    rw [div_eq_mul_inv,← inv_pow]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (beta_pos F _).le (norm_nonneg _))
    apply pow_le_pow_left₀ (by positivity)
    rw [← one_div]
    exact (div_le_iff₀ hnz).mpr (by linarith)
  refine H.trans ?_
  by_cases hn : n=0
  · norm_num [hn,eval_partial]
  let j := idx F n
  have hl := idx_left F (Nat.pos_of_ne_zero hn)
  have hr := idx_right F n
  apply ShiftCoord.block_envelope (D:=D F j) (beta_pos F _).le (norm_nonneg _)
  by_cases hd : n≤D F j
  · left
    refine ⟨hd,?_,correction_bound F hr z hzK⟩
    rw [beta_block F hl hr,if_pos hd]
  · right
    refine ⟨?_,beta_le_one F _,?_⟩
    · simpa only [m_succ] using hr
    · rw [part_Q F (le_of_not_ge hd) hr]
      exact (F (stage F j)).small z hzK

lemma r3_exact : (weights F).r3=1 := by
  apply le_antisymm
  · apply rate_le
    exact ⟨by norm_num,1,by norm_num,fun n=>by simpa only [weights_beta,one_pow,mul_one] using beta_le_one F n⟩
  · apply le_csInf (weights F).r3_good
    intro t ht
    obtain ⟨ht0,C,hC,hbound⟩ := ht
    by_contra! h
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le h).const_mul C
    have hlim' : Tendsto (fun n : ℕ=>C*t^n) atTop (𝓝 0) := by simpa only [mul_zero] using hlim
    have he := hlim'.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    have H := hbound (m F N)
    rw [weights_beta,beta_peak] at H
    exact (not_lt_of_ge H) (hN _ (m_ge F N))
lemma r_exact : (weights F).r=Real.exp 8 := by
  apply le_antisymm
  · apply rate_le
    exact ⟨Real.exp_pos _,1,zero_lt_one,fun n=>by simp [exact_powers]⟩
  · by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    have ht0 : 0<t := (weights F).r_nonneg.trans_lt ht
    have he := eventual_exp (weights F).r_good ht
    obtain ⟨n,hn,hn0⟩ := (he.and (eventually_gt_atTop (0:ℕ))).exists
    rw [exact_powers] at hn
    exact (not_lt_of_ge hn) (pow_lt_pow_left₀ ht' ht0.le hn0.ne')
lemma rx_lower : 1≤(weights F).rx (X F) := by
  rw [← r3_exact F]
  apply rate_mono (weights F).r3_good ((weights F).rx_good _)
  intro n
  have hcoord := (weights F).pow_coord (X F) n 0
  rw [Nat.zero_add,Weights.beta_zero,div_one,x_zero,mul_one] at hcoord
  have h := coord_le (((weights F).S^n : H →L[ℂ] H) (X F)) n
  rw [hcoord,Complex.norm_real,Real.norm_of_nonneg ((weights F).beta_pos _).le] at h
  exact h
lemma center_local (normal : NormalInput) : center∈(weights F).LocalRes (X F) := by
  have hs : Summable (fun n : ℕ=>16*Real.exp (-2*(n:ℝ))) := by
    simpa only [Real.exp_nat_mul,mul_comm] using
      (summable_geometric_of_lt_one (Real.exp_pos (-2)).le (Real.exp_lt_one_iff.mpr (by norm_num : (-2:ℝ)<0))).mul_left 16
  obtain ⟨g,hg,he⟩ := (weights F).solution normal (X F) U Metric.isOpen_ball
    (fun z hz=>norm_pos_on_K (U_subset_K hz)) _ hs (fun n z hz=>g_bound F n z (U_subset_K hz))
  exact ⟨delta,delta_pos,g,hg,he⟩
end Iteration

theorem counterexample (ta : TaylorInput) (co : CoeffInput) (normal : NormalInput) :
    ∃ (W : Weights) (x : H), x≠0 ∧ W.r3=1 ∧ W.r=Real.exp 8 ∧
       1≤W.rx x ∧ center∈W.LocalRes x ∧
       W.LocalSpec x≠Metric.closedBall 0 (W.rx x) ∧
       ¬Metric.closedBall 0 W.r3⊆W.LocalSpec x := by
  let F : ∀ s : Stage, Correction s := fun s=>Classical.choice (makeCorrection ta co s)
  let W := Iteration.weights F
  let x := Iteration.X F
  have hn := Iteration.x_nonzero F
  have hr3 := Iteration.r3_exact F
  have hr := Iteration.r_exact F
  have hx := Iteration.rx_lower F
  have hspec := Iteration.center_local F normal
  refine ⟨W,x,hn,hr3,hr,hx,hspec,?_,?_⟩
  · intro h
    have H : center∈Metric.closedBall (0:ℂ) (W.rx x) := by
      rw [Metric.mem_closedBall,dist_zero_right,center_norm]
      exact (by norm_num : (1:ℝ)/2≤1).trans hx
    rw [← h] at H
    exact H hspec
  · intro h
    have H : center∈Metric.closedBall (0:ℂ) W.r3 := by
      rw [Metric.mem_closedBall,dist_zero_right,center_norm,hr3]
      norm_num
    exact (h H) hspec
end
end Bourhim
