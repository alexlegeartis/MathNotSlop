import Base
namespace Johnson
lemma selectCore {k q r : ℕ} (hk : 4 ≤ k) (hq : 1 ≤ q) (hr : r < k)
    (hn : 18 ≤ k*q+r) :
    (q=3 ∧ r≤k-4) ∨
    ∃ s : ℕ, s≤3 ∧ s≤r ∧ r-s≤k-3 ∧ q+1≤3*q+s ∧ allowedCore (3*q+s) := by
  have h3 : q=3 → 5≤k := by
    intro h
    rw [h] at hn
    omega
  by_cases h : q=3 ∧ r≤k-4
  · exact .inl h
  right
  by_cases h0 : r≤k-3 ∧ q≠3
  · refine ⟨0,?_⟩
    unfold allowedCore
    repeat' constructor <;> omega
  by_cases h2 : q=2 ∨ q=3
  · refine ⟨2,?_⟩
    unfold allowedCore
    repeat' constructor <;> omega
  by_cases h1 : r≤k-2
  · refine ⟨1,?_⟩
    unfold allowedCore
    repeat' constructor <;> omega
  refine ⟨3,?_⟩
  unfold allowedCore
  repeat' constructor <;> omega
end Johnson
