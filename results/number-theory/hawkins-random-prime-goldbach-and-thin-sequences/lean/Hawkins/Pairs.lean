import Hawkins.Counts

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

open scoped Classical in
/-- Each unordered representation by distinct survivors appears once, smaller first. -/
def pairs (ω : Ω) (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter (fun p =>
    p.1 < p.2 ∧ p.1 + p.2 = N ∧ RandomPrime ω p.1 ∧ RandomPrime ω p.2)

lemma mem_pairs {ω : Ω} {N p q : ℕ} :
    (p,q) ∈ pairs ω N ↔ p < q ∧ p + q = N ∧ RandomPrime ω p ∧ RandomPrime ω q := by
  simp only [pairs, mem_filter, mem_product, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- For target n+3 the two column indices add up to n-1.
The smaller index ranges over exactly 0,...,⌊n/2⌋-1. -/
def weight (n j : ℕ) (ω : Ω) : ℝ :=
  if n-1-j < n/2 then X (n-1-j) ω else 0

lemma weight_known (n j : ℕ) : Known j (weight n j) := by
  intro ω η h
  unfold weight
  split_ifs with hj
  · exact ((X_known _).mono (by omega : n-1-j+1 ≤ j)) h
  · rfl

lemma weight_nonneg (n j : ℕ) (ω : Ω) : 0 ≤ weight n j ω := by
  unfold weight; split; exact X_nonneg _ _; exact le_rfl

lemma weight_le (n j : ℕ) (ω : Ω) : weight n j ω ≤ 1 := by
  unfold weight; split; exact X_le _ _; exact zero_le_one

lemma weight_sum (n : ℕ) (ω : Ω) :
    ∑ j ∈ range n, weight n j ω = hits (n/2) ω := by
  rw [show (∑ j ∈ range n, weight n j ω) =
      ∑ j ∈ range n, if j < n/2 then X j ω else 0 from
      sum_range_reflect (fun j => if j < n/2 then X j ω else 0) n]
  simp_rw [← mem_range]
  rw [sum_ite_mem, inter_eq_right.mpr (range_mono (Nat.div_le_self _ _))]
  rfl

lemma pairs_count (n : ℕ) (ω : Ω) :
    ((pairs ω (n+3)).card : ℝ) = ∑ j ∈ range n, weight n j ω * X j ω := by
  classical
  let P (j : ℕ) := n-1-j < n/2 ∧ X (n-1-j) ω = 1 ∧ X j ω = 1
  have hcard : ((range n).filter P).card = (pairs ω (n+3)).card := by
    apply card_bij (fun j _ => (n-1-j+2, j+2))
    · intro j hj
      obtain ⟨hj,hl,h₁,h₂⟩ := mem_filter.mp hj
      rw [mem_range] at hj
      exact mem_pairs.mpr ⟨by omega, by omega, (X_one _ _).mp h₁, (X_one _ _).mp h₂⟩
    · intro i _ j _ h
      exact Nat.add_right_cancel (congrArg Prod.snd h)
    · rintro ⟨p,q⟩ h
      obtain ⟨hlt,hs,hp,hq⟩ := mem_pairs.mp h
      have hp' := hp.1
      have hq' := hq.1
      have h₁ : n-1-(q-2)+2 = p := by omega
      have h₂ : q-2+2 = q := by omega
      refine ⟨q-2, mem_filter.mpr ⟨mem_range.mpr (by omega), by
        unfold P
        rw [X_one, X_one, h₁, h₂]
        exact ⟨by omega, hp, hq⟩⟩, Prod.ext h₁ h₂⟩
  rw [← hcard, ← sum_boole]
  apply sum_congr rfl
  intro j _
  rcases X_cases (n-1-j) ω with h₁|h₁ <;> rcases X_cases j ω with h₂|h₂ <;>
    simp [weight, h₁, h₂]

def compensator (n : ℕ) (ω : Ω) := ∑ j ∈ range n, weight n j ω * (M j ω)⁻¹

lemma compensator_bounds (n : ℕ) (ω : Ω) :
    hits (n/2) ω * (M n ω)⁻¹ ≤ compensator n ω ∧
      compensator n ω ≤ hits (n/2) ω * (M (n/2) ω)⁻¹ := by
  rw [← weight_sum, sum_mul, sum_mul]
  constructor
  · refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (weight_nonneg n j ω)
    exact inv_anti₀ (M_pos j ω) (M_mono ω (mem_range.mp hj).le)
  · refine sum_le_sum fun j hj => ?_
    by_cases hl : n/2 ≤ j
    · apply mul_le_mul_of_nonneg_left _ (weight_nonneg n j ω)
      exact (inv_anti₀ (M_pos _ ω) (M_mono ω hl))
    · simp [weight, show ¬ n-1-j < n/2 by omega]

theorem goldbach_deviation : ∀ᵐ ω ∂law,
    Tendsto (fun n => (((pairs ω (n+3)).card : ℝ) - compensator n ω) * log n ^ 2 / n)
      atTop (𝓝 0) := by
  simp_rw [pairs_count]
  exact weighted_deviation weight weight_known weight_nonneg weight_le 2

end Hawkins
