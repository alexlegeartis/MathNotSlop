import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
open Set Filter Topology BigOperators
namespace BG
noncomputable section

structure Gaps (p : ℝ) where
  t : ℕ → ℝ
  ell : ℕ → ℝ
  ell_pos : ∀ n, 0 < ell n
  t_pos : ∀ n, 0 < t n
  t_small : ∀ n, t n < 1 / 100
  step : ∀ n, t n = t (n+1) + ell n
  lim : Tendsto t atTop (𝓝 0)
  nonsum : ¬ Summable (fun n => (ell n) ^ (p-1))

def exponent (p : ℝ) := 1/(p-1)
def raw (p : ℝ) (n : ℕ) := 1/((n:ℝ)+1) ^ exponent p

lemma raw_pos (p : ℝ) (n : ℕ) : 0 < raw p n := by
  unfold raw
  positivity
lemma raw_sum {p : ℝ} (hp : 1<p) (hp2 : p<2) : Summable (raw p) := by
  have he : 1 < exponent p := by
    unfold exponent
    exact (lt_div_iff₀ (by linarith : 0<p-1)).2 (by linarith)
  have h := (Real.summable_one_div_nat_add_rpow 1 (exponent p)).2 he
  refine h.congr fun n => ?_
  unfold raw
  rw [abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
def scale (p : ℝ) : ℝ := 1/(100*((∑' n, raw p n)+1))
lemma scale_pos (p : ℝ) : 0<scale p := by
  unfold scale
  have h : 0 ≤ ∑' n, raw p n := tsum_nonneg fun n => (raw_pos p n).le
  positivity
def gapsize (p : ℝ) (n : ℕ) := scale p * raw p n
lemma gap_pos (p : ℝ) (n : ℕ) : 0<gapsize p n := mul_pos (scale_pos p) (raw_pos p n)
lemma gap_sum {p : ℝ} (hp : 1<p) (hp2 : p<2) : Summable (gapsize p) := (raw_sum hp hp2).mul_left _
def tail (p : ℝ) (n : ℕ) := (∑' k, gapsize p k) - ∑ k ∈ Finset.range n, gapsize p k
lemma tail_step (p : ℝ) (n : ℕ) : tail p n = tail p (n+1)+gapsize p n := by
  unfold tail
  rw [Finset.sum_range_succ]
  ring
lemma tail_eq {p : ℝ} (hp : 1<p) (hp2 : p<2) (n : ℕ) :
    tail p n = ∑' k, gapsize p (k+n) := by
  unfold tail
  have hs := (gap_sum hp hp2).sum_add_tsum_nat_add n
  linarith
lemma tail_pos {p : ℝ} (hp : 1<p) (hp2 : p<2) (n : ℕ) : 0<tail p n := by
  rw [tail_eq hp hp2]
  have hs : Summable (fun k : ℕ => gapsize p (k+n)) := (summable_nat_add_iff n).2 (gap_sum hp hp2)
  exact (gap_pos p n).trans_le (by simpa using hs.le_tsum 0 (fun k _ => (gap_pos p (k+n)).le))
lemma tail_small {p : ℝ} (hp : 1<p) (hp2 : p<2) (n : ℕ) : tail p n < 1/100 := by
  unfold tail
  have hsum : 0≤∑ k ∈ Finset.range n, gapsize p k :=
    Finset.sum_nonneg fun k _ => (gap_pos p k).le
  have hraw : 0≤∑' n, raw p n := tsum_nonneg fun n => (raw_pos p n).le
  have h : (∑' k, gapsize p k)= scale p * ∑' k, raw p k := by
    simp [gapsize,tsum_mul_left]
  rw [h]
  have hlt : scale p * (∑' k, raw p k) < 1/100 := by
    unfold scale
    have hh : 0 < 100*((∑' k, raw p k)+1) := by positivity
    rw [one_div,mul_comm, ← div_eq_mul_inv]
    exact (div_lt_iff₀ hh).2 (by ring_nf; linarith)
  linarith
lemma tail_lim {p : ℝ} (hp : 1<p) (hp2 : p<2) : Tendsto (tail p) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∑' k, gapsize p k) atTop (𝓝 (∑' k, gapsize p k))).sub (gap_sum hp hp2).hasSum.tendsto_sum_nat
  change Tendsto (fun n : ℕ => (∑' k, gapsize p k) - ∑ k ∈ Finset.range n, gapsize p k) atTop (𝓝 0)
  simpa only [sub_self] using h
lemma gap_power {p : ℝ} (hp : 1<p) (n : ℕ) :
    (gapsize p n) ^ (p-1) = ((scale p) ^ (p-1)) * (1/((n:ℝ)+1)) := by
  unfold gapsize raw
  rw [Real.mul_rpow (scale_pos p).le (by positivity), Real.div_rpow (by norm_num) (by positivity),
    Real.one_rpow, ← Real.rpow_mul (by positivity : 0≤(n:ℝ)+1)]
  have he : exponent p * (p-1)=1 := by unfold exponent; exact div_mul_cancel₀ _ (by linarith : p-1≠0)
  rw [he, Real.rpow_one]
lemma gap_nonsum {p : ℝ} (hp : 1<p) :
    ¬Summable (fun n => (gapsize p n) ^ (p-1)) := by
  intro hs
  have hc : 0 < scale p ^ (p-1) := Real.rpow_pos_of_pos (scale_pos p) _
  have hh := hs.mul_left ((scale p ^ (p-1))⁻¹)
  have hh' : Summable (fun n : ℕ => 1/ |(n:ℝ)+1| ^ (1:ℝ)) := by
    refine hh.congr fun n => ?_
    rw [gap_power hp,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1),Real.rpow_one,←mul_assoc,
      inv_mul_cancel₀ hc.ne',one_mul]
  have := (Real.summable_one_div_nat_add_rpow 1 1).1 hh'
  exact (lt_irrefl _ this)
def makeGaps {p : ℝ} (hp : 1<p) (hp2 : p<2) : Gaps p :=
  ⟨tail p,gapsize p,gap_pos p,tail_pos hp hp2,tail_small hp hp2,tail_step p,tail_lim hp hp2,gap_nonsum hp⟩

lemma Gaps.decreasing {p : ℝ} (g : Gaps p) : StrictAnti g.t :=
  strictAnti_nat_of_succ_lt fun n => by have h := g.step n; have hp := g.ell_pos n; linarith

def Gaps.mid {p : ℝ} (g : Gaps p) (n : ℕ) := (g.t n + g.t (n+1))/2
lemma Gaps.mid_eq {p : ℝ} (g : Gaps p) (n : ℕ) :
    g.mid n = g.t (n+1)+g.ell n/2 := by unfold Gaps.mid; linarith [g.step n]
lemma Gaps.mid_pos {p : ℝ} (g : Gaps p) (n : ℕ) : 0<g.mid n := by
  unfold Gaps.mid; positivity [g.t_pos n,g.t_pos (n+1)]
lemma Gaps.mid_sep {p : ℝ} (g : Gaps p) (n k : ℕ) : g.ell n/2 ≤ |g.mid n-g.t k| := by
  rcases le_or_gt k n with hk|hk
  · have hh := g.decreasing.antitone hk
    have h1 : g.mid n-g.t k ≤ 0 := by rw [g.mid_eq n]; linarith [g.step n,g.ell_pos n]
    rw [abs_of_nonpos h1,g.mid_eq n]
    linarith [g.step n]
  · have hh := g.decreasing.antitone (Nat.succ_le_of_lt hk)
    have h1 : 0≤g.mid n-g.t k := by rw [g.mid_eq n]; linarith [g.ell_pos n]
    rw [abs_of_nonneg h1,g.mid_eq n]
    linarith
lemma Gaps.mid_sep_zero {p : ℝ} (g : Gaps p) (n : ℕ) : g.ell n/2 ≤ |g.mid n| := by
  rw [abs_of_pos (g.mid_pos n),g.mid_eq n]; linarith [g.t_pos (n+1)]

end
end BG
