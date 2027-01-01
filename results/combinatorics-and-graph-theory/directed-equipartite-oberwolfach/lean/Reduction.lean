import Core
import Mathlib.Data.Nat.Prime.Basic
namespace Oberwolfach

def Conditions (m n t : ℕ) : Prop :=
  t ∣ m*n ∧ (n = 2 → 2 ∣ t) ∧
  ¬ (m = 1 ∧ ((n = 6 ∧ t = 3) ∨ (n = 4 ∧ t = 4) ∨ (n = 6 ∧ t = 6)))

def Classification : Prop :=
  ∀ m n t : ℕ, 1 ≤ m → 2 ≤ n → 2 ≤ t → (Complete n m t ↔ Conditions m n t)

theorem reduction
    (necessity : ∀ m n t : ℕ, 1 ≤ m → 2 ≤ n → 2 ≤ t → Complete n m t → Conditions m n t)
    (sectionTen :
      (∀ t p : ℕ, t.Prime → t % 2 = 1 → p.Prime → 5 ≤ p → Complete (2*p) t t) →
      (∀ m : ℕ, m.Prime → 41 ≤ m → Complete 6 m 3) →
      ∀ m n t : ℕ, 1 ≤ m → 2 ≤ n → 2 ≤ t → Conditions m n t → Complete n m t)
    (triangles : ∀ m n : ℕ, 1 ≤ m → 3 ≤ n → 3 ∣ m*n → ¬ (m=1 ∧ n=6) → Complete n m 3)
    (known : ∀ n t : ℕ, 3 ≤ n → t.Prime → 5 ≤ t →
      (n%2=1 ∨ n%4=0 ∨ n%6=0) → Complete n t t)
    (small : ∀ n t : ℕ, (n=10 ∨ n=14 ∨ n=22) → t.Prime → 5 ≤ t → Complete n t t)
    (large : ∀ u h t : ℕ, 4 ≤ u → (h=2 ∨ h=4) → t.Prime → 5 ≤ t → Complete (6*u+h) t t) :
    Classification := by
  have main : ∀ n t : ℕ, 3 ≤ n → t.Prime → 5 ≤ t → Complete n t t := by
    intro n t hn ht h5
    by_cases h : n%2=1 ∨ n%4=0 ∨ n%6=0
    · exact known n t hn ht h5 h
    by_cases h' : n=10 ∨ n=14 ∨ n=22
    · exact small n t h' ht h5
    have hu : 4 ≤ n/6 := by omega
    have hr : n%6 = 2 ∨ n%6 = 4 := by omega
    have hh := large (n/6) (n%6) t hu hr ht h5
    rwa [Nat.div_add_mod] at hh
  intro m n t hm hn ht
  refine ⟨necessity m n t hm hn ht, ?_⟩
  refine sectionTen ?_ ?_ m n t hm hn ht
  · intro r p hr ho _ hp
    have := hr.two_le
    by_cases e : r=3
    · subst r
      exact triangles 3 (2*p) (by omega) (by omega) ⟨2*p,rfl⟩ (by omega)
    exact main (2*p) r (by omega) hr (by omega)
  · intro a _ ha
    exact triangles a 6 (by omega) (by omega) (by omega) (by omega)
end Oberwolfach
