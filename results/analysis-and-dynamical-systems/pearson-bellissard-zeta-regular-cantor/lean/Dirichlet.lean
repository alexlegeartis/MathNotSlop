import AbelBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Convex.Slope

namespace AbelBridge
open Set Filter
open scoped Topology
noncomputable section

def N (n : ℕ) : ℝ := (n:ℝ)+1

theorem N_pos (n : ℕ) : 0<N n := by unfold N; positivity

theorem N_one_le (n : ℕ) : 1≤N n := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) n]

/-- The real zeta Dirichlet series, on the needed domain s>1. -/
def zterm (s : ℝ) (n : ℕ) : ℝ := (N n)^(-s)
def zeta (s : ℝ) : ℝ := ∑' n, zterm s n

theorem zterm_pos (s : ℝ) (n : ℕ) : 0<zterm s n := Real.rpow_pos_of_pos (N_pos n) _
theorem zterm_summable {s : ℝ} (hs : 1<s) : Summable (zterm s) := by
  have hb : -s < -1 := by linarith
  have ht := (Real.summable_nat_rpow.mpr hb)
  change Summable (fun n : ℕ => ((n:ℝ)+1)^(-s))
  simpa [Nat.cast_add] using (summable_nat_add_iff 1).2 ht

theorem zeta_pos {s : ℝ} (hs : 1<s) : 0<zeta s := by
  unfold zeta
  exact (zterm_summable hs).tsum_pos (fun n => (zterm_pos s n).le) 0 (zterm_pos s 0)
theorem zterm_cont (n : ℕ) : Continuous (fun s => zterm s n) := by
  unfold zterm
  apply (continuous_const.rpow continuous_neg)
  intro _
  exact Or.inl (N_pos n).ne'
theorem zeta_not_summable_one : ¬ Summable (zterm 1) := by
  intro h
  change Summable (fun n:ℕ => ((n:ℝ)+1)^(-(1:ℝ))) at h
  have hh : Summable (fun n:ℕ => (n:ℝ)^(-(1:ℝ))) :=
    (summable_nat_add_iff 1).1 (by simpa [zterm,N,Nat.cast_add] using h)
  have hp := Real.summable_nat_rpow.mp hh
  norm_num at hp

theorem zeta_at_one : Tendsto zeta (𝓝[>] 1) atTop := by
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (zterm_pos 1 n).le)).1 zeta_not_summable_one
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨n,hn⟩ := (hdiv.eventually (eventually_gt_atTop b)).exists
  have hcont : Continuous (fun t => ∑ i ∈ Finset.range n, zterm t i) :=
    continuous_finsetSum _ (fun i _=>zterm_cont i)
  have he : ∀ᶠ t in 𝓝[>] (1:ℝ), b<∑ i∈Finset.range n,zterm t i :=
    ((hcont.continuousAt (x:=1)).tendsto.eventually (Ioi_mem_nhds hn)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  exact ht.le.trans ((zterm_summable ht').sum_le_tsum _ (fun i _=>(zterm_pos t i).le))

open Finset
theorem upper_event (a : ℕ → ℝ) (M L : ℝ) (hM : ∀ n, |a n| ≤ M)
    (hc : Tendsto (fun n : ℕ => (∑ i ∈ range n, a i)/(n:ℝ)) atTop (𝓝 L))
    (b : ℝ) (hb : L < b) :
    ∀ᶠ q : ℝ in 𝓝[>] 1, (∑' n, a n*zterm q n)/zeta q < b := by
  obtain ⟨u,hu,hb'⟩ := exists_between hb
  obtain ⟨C,hC⟩ := from_cesaro a L hc hu
  filter_upwards [zeta_at_one.eventually (eventually_gt_atTop (C/(b-u))),
    self_mem_nhdsWithin] with q hq ht
  change 1 < q at ht
  have hs : Summable (fun n => a n*zterm q n) := by
    apply Summable.of_norm_bounded ((zterm_summable ht).mul_left M)
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zterm_pos q n)]
    exact mul_le_mul_of_nonneg_right (hM n) (zterm_pos q n).le
  have hmono : Antitone (zterm q) := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (N_pos i)
      (by unfold N; gcongr) (by linarith)
  have hh := hs.sub ((zterm_summable ht).mul_left u)
  have H := upper (fun n => a n-u) (zterm q) C hC (fun n => (zterm_pos q n).le)
    hmono (by simpa only [sub_mul] using hh)
  simp_rw [sub_mul] at H
  rw [hs.tsum_sub ((zterm_summable ht).mul_left u), tsum_mul_left,
      show zterm q 0 = 1 by simp [zterm,N], mul_one] at H
  apply (div_lt_iff₀ (zeta_pos ht)).mpr
  have hlt := (div_lt_iff₀ (sub_pos.mpr hb')).mp hq
  change _ - u*zeta q ≤ C at H
  linarith

theorem dirichlet_abel (a : ℕ → ℝ) (M L : ℝ) (hM : ∀ n, |a n| ≤ M)
    (hc : Tendsto (fun n : ℕ => (∑ i ∈ range n, a i)/(n:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun q : ℝ => (∑' n, a n*zterm q n)/zeta q) (𝓝[>] 1) (𝓝 L) := by
  apply tendsto_order.mpr
  refine ⟨?_,upper_event a M L hM hc⟩
  intro b hb
  have hn := upper_event (fun n => -a n) M (-L) (by simpa using hM)
    (by simpa only [sum_neg_distrib, neg_div] using hc.neg) (-b) (neg_lt_neg hb)
  simpa only [neg_mul, tsum_neg, neg_div, neg_lt_neg_iff] using hn
end
end AbelBridge
