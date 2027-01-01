import Arrival
import Weighted
import Ranks
open Filter Topology
namespace SP
noncomputable section

def xarr (ω : Ω) (j : ℕ) := Real.log (gamma ω j)
lemma xarr_mono {ω : Ω} (h : ∀ i, 0 < ω i) :
    ∀ i j, 0 < i → i < j → xarr ω i < xarr ω j := by
  intro i j hi hj
  exact Real.log_lt_log (gamma_pos h hi) (gamma_mono h hj)
lemma xarr_meas (j : ℕ) : Measurable (fun ω : Ω => xarr ω j) :=
  Real.measurable_log.comp (gamma_meas j)
lemma err_zero {ω : Ω} (hp : ∀ i, 0 < ω i)
    (h : Tendsto (fun n : ℕ => gamma ω n / n) atTop (𝓝 1)) :
    Tendsto (err (xarr ω)) atTop (𝓝 0) := by
  have H := (Real.continuousAt_log one_ne_zero).tendsto.comp h
  have HH := H.neg
  rw [Real.log_one,neg_zero] at HH
  refine HH.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  change -Real.log (gamma ω n / n) = Real.log n - Real.log (gamma ω n)
  rw [Real.log_div (gamma_pos hp (by omega)).ne' (by positivity)]
  ring
lemma next_ratio {ω : Ω} (h : Tendsto (fun n : ℕ => gamma ω n / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => gamma ω (n+1) / n) atTop (𝓝 1) := by
  have H := h.comp (tendsto_add_atTop_nat 1)
  have H'' : Tendsto (fun n : ℕ => (1:ℝ)+1/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have J := H.mul H''
  simp only [one_mul] at J
  refine J.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  change gamma ω (n+1)/((n+1:ℕ):ℝ) * (1+1/(n:ℝ)) = _
  push_cast
  field_simp
lemma rank_uni {ω : Ω} {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => gamma ω n / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => uni ω n ⌊r*(n:ℝ)⌋₊) atTop (𝓝 r) := by
  have H := h.comp (Tent.rank_fraction hr).1
  have H' := (H.mul (Tent.rank_fraction hr).2).div (next_ratio h) one_ne_zero
  simp only [one_mul,div_one] at H'
  refine H'.congr' ?_
  filter_upwards [(Tent.rank_fraction hr).1.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with n hj hn
  have hj' : (⌊r*(n:ℝ)⌋₊:ℝ) ≠ 0 := by positivity
  have hn' : (n:ℝ) ≠ 0 := by positivity
  change (gamma ω ⌊r*(n:ℝ)⌋₊ / (⌊r*(n:ℝ)⌋₊:ℝ) * ((⌊r*(n:ℝ)⌋₊:ℝ)/n)) /
    (gamma ω (n+1)/n) = gamma ω ⌊r*(n:ℝ)⌋₊ / gamma ω (n+1)
  have E : gamma ω ⌊r*(n:ℝ)⌋₊ / (⌊r*(n:ℝ)⌋₊:ℝ) * ((⌊r*(n:ℝ)⌋₊:ℝ)/n) = gamma ω ⌊r*(n:ℝ)⌋₊ / n := by field_simp
  rw [E, div_div_div_cancel_right₀ hn']
end
end SP
