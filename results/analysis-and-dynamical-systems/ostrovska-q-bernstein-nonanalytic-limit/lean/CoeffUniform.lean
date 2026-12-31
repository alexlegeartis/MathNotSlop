import Basis
open Filter Set Finset
open scoped Topology BigOperators
noncomputable section
namespace QB

def fac (q : ℝ) (n k i : ℕ) : ℝ := (q^k-q^i)/(q^n-q^i)

theorem cm_step_all {q : ℝ} (hq : 1<q) {n k m : ℕ} (hm : m<n) (hk : k≤n) :
    cm q n k (m+1)=cm q n k m * fac q n k m := by
  by_cases h : m<k
  · exact cm_step hq h hk
  · rw [cm_lt_index (show k<m+1 by omega)]
    by_cases h' : k<m
    · rw [cm_lt_index h',zero_mul]
    · have heq : k=m := by omega
      subst k
      simp [fac]

theorem cm_prod_all {q : ℝ} (hq : 1<q) {n k m : ℕ} (hm : m≤n) (hk : k≤n) :
    cm q n k m = ∏ i ∈ range m, fac q n k i := by
  induction m with
  | zero => simp [cm_zero hq]
  | succ m ih => rw [prod_range_succ,cm_step_all hq (by omega) hk,ih (by omega)]

theorem factor_difference {q : ℝ} (hq : 1<q) {n k i : ℕ} (hk : k≤n) (hi : i<n) :
    |fac q n k i-node q n k| ≤ (q^i-1)/(q^n-q^i) := by
  have hn := hp q hq n (by omega)
  have hden := sub_pos.mpr (pow_lt_pow_right₀ hq hi)
  have hi0 : 0≤q^i-1 := by
    have H := pow_le_pow_right₀ hq.le (Nat.zero_le i)
    simpa using sub_nonneg.mpr H
  have hEq : fac q n k i-node q n k=-(q^i-1)*(1-node q n k)/(q^n-q^i) := by
    unfold fac node
    field_simp [hn.ne',hden.ne']
    <;> ring
  rw [hEq,abs_div,abs_mul,abs_neg,abs_of_nonneg hi0,abs_of_nonneg (sub_nonneg.mpr (node_le_one hq hk)),abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ hden.le
  nlinarith [mul_nonneg hi0 (node_nonneg hq n k)]

theorem factor_uniform {q : ℝ} (hq : 1<q) (i : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ N, ∀ n≥N, ∀ k≤n, |fac q n k i-node q n k| < ε := by
  have hpow : Tendsto (fun n : ℕ => q^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hpow.eventually (eventually_gt_atTop (q^i+(q^i-1)/ε+1)))
  refine ⟨max N (i+1),fun n hn k hk => ?_⟩
  have hi : i<n := by omega
  apply lt_of_le_of_lt (factor_difference hq hk hi)
  apply (div_lt_iff₀ (sub_pos.mpr (pow_lt_pow_right₀ hq hi))).2
  have H := hN n (by omega)
  have H' := (div_lt_iff₀ hε).1 (show (q^i-1)/ε < q^n-q^i by linarith)
  nlinarith

theorem mono_uniform {q : ℝ} (hq : 1<q) (m : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ N, ∀ n≥N, ∀ k≤n, |cm q n k m-(node q n k)^m| < ε := by
  induction m generalizing ε with
  | zero => exact ⟨0,fun n hn k hk => by simp [cm_zero hq,hε]⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih (show 0<ε/4 by linarith)
    obtain ⟨L,hL⟩ := factor_uniform hq m (show 0<min 1 (ε/2) by positivity)
    refine ⟨max (max N L) (m+1),fun n hn k hk => ?_⟩
    have h1 := hN n (by omega) k hk
    have h2 := hL n (by omega) k hk
    have h2a := (lt_min_iff.mp h2).1
    have h2b := (lt_min_iff.mp h2).2
    have hx : |node q n k| ≤ 1 := by rw [abs_of_nonneg (node_nonneg hq n k)]; exact node_le_one hq hk
    have hf : |fac q n k m| ≤ 2 := by
      calc
        |fac q n k m| = |fac q n k m-node q n k+node q n k| := by ring_nf
        _ ≤ |fac q n k m-node q n k|+|node q n k| := abs_add_le ..
        _ ≤ 2 := by linarith
    rw [cm_step_all hq (by omega) hk,pow_succ]
    have heq : cm q n k m*fac q n k m-node q n k ^ m*node q n k =
        (cm q n k m-node q n k^m)*fac q n k m+node q n k^m*(fac q n k m-node q n k) := by ring
    rw [heq]
    apply lt_of_le_of_lt (abs_add_le ..)
    rw [abs_mul,abs_mul,abs_pow]
    have hxpow : |node q n k|^m≤1 := pow_le_one₀ (abs_nonneg _) hx
    have H1 : |cm q n k m-node q n k^m| * |fac q n k m| ≤ |cm q n k m-node q n k^m| * 2 :=
      mul_le_mul_of_nonneg_left hf (abs_nonneg _)
    have H2 : |node q n k|^m* |fac q n k m-node q n k| ≤ 1* |fac q n k m-node q n k| :=
      mul_le_mul_of_nonneg_right hxpow (abs_nonneg _)
    linarith

end QB
