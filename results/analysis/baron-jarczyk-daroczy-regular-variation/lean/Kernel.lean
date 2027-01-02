import Base
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.UniformSpace.UniformApproximation
open Filter Set Topology Finset
namespace Dar
noncomputable section
/-- The probability averaging operator on a bounded function of the next state. -/
def K (g : ℝ→ℝ) (x : ℝ) := ∑' n : ℕ, wt x n*g (jump x n)
def Kpart (g : ℝ→ℝ) (N : ℕ) (x : ℝ) := ∑ n∈range N, wt x n*g (jump x n)
lemma K_summable_local {g : ℝ→ℝ} {x B : ℝ} (hx : 0<x)
    (hg : ∀ n, |g (jump x n)|≤B) : Summable (fun n=>wt x n*g (jump x n)) := by
  apply ((wt_summable hx).mul_right B).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wt_nonneg hx n)]
  exact mul_le_mul_of_nonneg_left (hg n) (wt_nonneg hx n)
lemma K_summable {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) {x : ℝ} (hx : 0<x) :
    Summable (fun n=>wt x n*g (jump x n)) := K_summable_local hx fun n=>hg _ (jump_pos hx n)
lemma K_bound_local {g : ℝ→ℝ} {x B : ℝ} (hx : 0<x)
    (hg : ∀ n, |g (jump x n)|≤B) : |K g x|≤B := by
  have H := ((wt_summable hx).hasSum.mul_right B)
  rw [wt_tsum hx,one_mul] at H
  exact (by
    simpa only [Real.norm_eq_abs,K] using
      (K_summable_local hx hg).hasSum.norm_le_of_bounded H (fun n=>by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wt_nonneg hx n)]
        exact mul_le_mul_of_nonneg_left (hg n) (wt_nonneg hx n)))
lemma K_bound {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) : Bounded (K g) B :=
  fun x hx=>K_bound_local hx fun n=>hg _ (jump_pos hx n)
lemma K_sub {g h : ℝ→ℝ} {B C : ℝ} (hg : Bounded g B) (hh : Bounded h C)
    {x : ℝ} (hx : 0<x) : K g x-K h x=K (fun y=>g y-h y) x := by
  unfold K
  rw [← (K_summable hg hx).tsum_sub (K_summable hh hx)]
  apply tsum_congr fun n=>by ring
lemma K_diff {g h : ℝ→ℝ} {B C D x : ℝ} (hg : Bounded g B) (hh : Bounded h C) (hx : 0<x)
    (hd : ∀ n, |g (jump x n)-h (jump x n)|≤D) : |K g x-K h x|≤D := by
  rw [K_sub hg hh hx]
  exact K_bound_local hx hd
lemma K_const (c : ℝ) {x : ℝ} (hx : 0<x) : K (fun _=>c) x=c := by
  unfold K
  rw [(wt_summable hx).tsum_mul_right,wt_tsum hx,one_mul]
lemma K_mono {g h : ℝ→ℝ} {B C : ℝ} (hg : Bounded g B) (hh : Bounded h C)
    {x : ℝ} (hx : 0<x) (hle : ∀ n,g (jump x n)≤h (jump x n)) : K g x≤K h x :=
  (K_summable hg hx).tsum_le_tsum (fun n=>mul_le_mul_of_nonneg_left (hle n) (wt_nonneg hx n))
    (K_summable hh hx)
lemma K_lower {g : ℝ→ℝ} {B m : ℝ} (hg : Bounded g B) (hm : ∀ y>0,m≤g y)
    {x : ℝ} (hx : 0<x) : m≤K g x := by
  have H := K_mono (g:=fun _=>m) (show Bounded (fun _=>m) |m| from fun _ _=>le_rfl)
    hg hx (fun n=>hm _ (jump_pos hx n))
  rwa [K_const m hx] at H
lemma K_tail {g : ℝ→ℝ} {B x : ℝ} (hg : Bounded g B) (hx : 0<x) (N : ℕ) :
    |K g x-Kpart g N x|≤B*(x/(x+N)) := by
  have H := (K_summable hg hx).sum_add_tsum_nat_add N
  have W := (wt_summable hx).sum_add_tsum_nat_add N
  rw [wt_sum hx,wt_tsum hx] at W
  have W' : (∑' n : ℕ,wt x (n+N))=x/(x+N) := by linarith
  have hw : HasSum (fun n : ℕ=>wt x (n+N)) (x/(x+N)) := by
    rw [←W']; exact ((summable_nat_add_iff N).mpr (wt_summable hx)).hasSum
  have h := ((summable_nat_add_iff N).mpr (K_summable hg hx)).hasSum
  have hn := h.norm_le_of_bounded (hw.mul_right B) fun n=>by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wt_nonneg hx (n+N))]
    exact mul_le_mul_of_nonneg_left (hg _ (jump_pos hx _)) (wt_nonneg hx _)
  have he : K g x-Kpart g N x=(∑' n : ℕ,wt x (n+N)*g (jump x (n+N))) := by
    unfold K Kpart; linarith
  rw [he,mul_comm]
  exact (by simpa only [Real.norm_eq_abs] using hn)
lemma partial_cont {g : ℝ→ℝ} (hg : ContinuousOn g (Ioi 0)) (N : ℕ) :
    ContinuousOn (Kpart g N) (Ioi 0) := by
  unfold Kpart
  apply continuousOn_finset_sum _ fun n hn=>?_
  exact (wt_cont n).mul (hg.comp (jump_cont n).continuousOn (fun x hx=>jump_pos hx n))
lemma K_cont {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) (hc : ContinuousOn g (Ioi 0)) :
    ContinuousOn (K g) (Ioi 0) := by
  have hB : 0≤B := (abs_nonneg (g 1)).trans (hg 1 zero_lt_one)
  have H : TendstoLocallyUniformlyOn (Kpart g) (K g) atTop (Ioi 0) := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε x hx
    refine ⟨Ioo 0 (x+1),mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx (by linarith)),?_⟩
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (B*(x+1))).eventually (gt_mem_nhds hε)
    filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with N hN hNpos y hy
    change dist (K g y) (Kpart g N y)<ε
    rw [Real.dist_eq]
    refine (K_tail hg hy.1 N).trans_lt ((?_:B*(y/(y+N))≤B*(x+1)/(N:ℝ)).trans_lt hN)
    have hN0 : (0:ℝ)<N := by exact_mod_cast hNpos
    rw [←mul_div_assoc]
    exact (div_le_div_of_nonneg_left (mul_nonneg hB hy.1.le) hN0 (by linarith [hy.1])).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2.le hB) hN0.le)
  exact H.continuousOn (Frequently.of_forall (partial_cont hc))
end
end Dar
