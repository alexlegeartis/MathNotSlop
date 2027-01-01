import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

open Set Filter Topology
open scoped BigOperators
namespace Mykh
noncomputable section
variable {X : Type*} [TopologicalSpace X]
def hat (u : ℝ) (k : ℕ) := max 0 (1-|u-(k:ℝ)|)
def interp (F : ℕ→X→ℝ) (U : X→ℝ) (a : X) : ℝ :=
  ∑ᶠ k : ℕ, hat (U a) k * F k a
lemma hat_cont (k : ℕ) : Continuous (fun u : ℝ => hat u k) :=
  continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs))
lemma hat_zero (u : ℝ) (k : ℕ) (h : 1 ≤ |u-(k:ℝ)|) : hat u k = 0 := by
  exact max_eq_left (sub_nonpos.mpr h)
lemma interp_cont (F : ℕ→X→ℝ) (U : X→ℝ) (hF : ∀ k, Continuous (F k))
    (hU : Continuous U) : Continuous (interp F U) := by
  classical
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨N,hN⟩ := exists_nat_gt (U a+2)
  have he : ∀ᶠ y in 𝓝 a, U y < (N:ℝ)-1 :=
    (hU.continuousAt.eventually (gt_mem_nhds (show U a < (N:ℝ)-1 by linarith)))
  have heq : ∀ᶠ y in 𝓝 a, interp F U y =
      ∑ k ∈ Finset.range N, hat (U y) k * F k y := by
    filter_upwards [he] with y hy
    unfold interp
    apply finsum_eq_sum_of_support_subset
    intro k hk
    by_contra hnot
    have hn : N ≤ k := by simpa using hnot
    have hkn : (N:ℝ) ≤ k := by exact_mod_cast hn
    have H : 1 ≤ |U y-(k:ℝ)| := by
      exact (show 1 ≤ -(U y-(k:ℝ)) by linarith).trans (neg_le_abs _)
    exact hk (by change hat (U y) k * F k y = 0; rw [hat_zero _ _ H,zero_mul])
  have hc : Continuous (fun y => ∑ k∈Finset.range N, hat (U y) k * F k y) :=
    continuous_finsetSum _ (fun k _ => ((hat_cont k).comp hU).mul (hF k))
  exact hc.continuousAt.congr (heq.mono fun y hy => hy.symm)

lemma interp_formula (F : ℕ→X→ℝ) (U : X→ℝ) (a : X) (hu : 0 ≤ U a) :
    interp F U a =
      (1-(U a-(⌊U a⌋₊:ℕ))) * F ⌊U a⌋₊ a + (U a-(⌊U a⌋₊:ℕ)) * F (⌊U a⌋₊+1) a := by
  classical
  let k := ⌊U a⌋₊
  have hk : (k:ℝ) ≤ U a := Nat.floor_le hu
  have hk' : U a < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hs : Function.support (fun j => hat (U a) j * F j a) ⊆ (↑({k,k+1}:Finset ℕ) : Set ℕ) := by
    intro j hj
    by_contra h
    have hn : j ≠ k ∧ j ≠ k+1 := by simpa using h
    have hr : j < k ∨ k+1 < j := by omega
    have H : 1 ≤ |U a-(j:ℝ)| := by
      rcases hr with a'|b'
      · have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1≤k by omega)
        exact (show 1 ≤ U a-(j:ℝ) by linarith).trans (le_abs_self _)
      · have h' : (k:ℝ)+2 ≤ j := by exact_mod_cast (show k+2≤j by omega)
        exact (show 1 ≤ -(U a-(j:ℝ)) by linarith).trans (neg_le_abs _)
    exact hj (by change hat (U a) j * F j a = 0; rw [hat_zero _ _ H,zero_mul])
  unfold interp
  rw [finsum_eq_sum_of_support_subset _ hs,Finset.sum_pair (show k ≠ k+1 by omega)]
  have h0 : hat (U a) k = 1-(U a-(k:ℝ)) := by
    unfold hat
    rw [abs_of_nonneg (sub_nonneg.mpr hk),max_eq_right (by linarith)]
  have h1 : hat (U a) (k+1) = U a-(k:ℝ) := by
    unfold hat
    push_cast
    rw [abs_of_nonpos (by linarith),max_eq_right (by linarith)]
    ring
  rw [h0,h1]

lemma interp_bound (F : ℕ→X→ℝ) (U : X→ℝ) (a : X) (r : ℕ) (y ε : ℝ)
    (hu : (r:ℝ)+2 ≤ U a) (hε : 0 ≤ ε)
    (h : ∀ k ≥ r, |F k a-y| ≤ ε) :
    |interp F U a-y| ≤ ε := by
  have hn : 0 ≤ U a := by linarith [show 0≤(r:ℝ) by positivity]
  let k := ⌊U a⌋₊
  have hk : (k:ℝ) ≤ U a := Nat.floor_le hn
  have hk' : U a < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : r ≤ k := by
    by_contra! hlt
    have H : (k:ℝ)+1 ≤ r := by exact_mod_cast (show k+1≤r by omega)
    linarith
  rw [interp_formula F U a hn]
  change |(1-(U a-(k:ℝ)))*F k a + (U a-(k:ℝ))*F (k+1) a-y| ≤ ε
  let θ := U a-(k:ℝ)
  have hθ : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ' : 0 ≤ 1-θ := by dsimp [θ]; linarith
  calc
    _ = |(1-θ)*(F k a-y)+θ*(F (k+1) a-y)| := by
      congr 1; dsimp [θ]; ring
    _ ≤ |(1-θ)*(F k a-y)| + |θ*(F (k+1) a-y)| := abs_add_le _ _
    _ = (1-θ)*|F k a-y|+θ*|F (k+1) a-y| := by rw [abs_mul,abs_mul,abs_of_nonneg hθ',abs_of_nonneg hθ]
    _ ≤ (1-θ)*ε+θ*ε := add_le_add (mul_le_mul_of_nonneg_left (h k hr) hθ')
      (mul_le_mul_of_nonneg_left (h (k+1) (by omega)) hθ)
    _ = ε := by ring
end
end Mykh
