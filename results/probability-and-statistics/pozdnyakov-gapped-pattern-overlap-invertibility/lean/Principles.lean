import Base
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
namespace Poz
lemma shortFinite {A : Type*} [Finite A] (n : ℕ) :
    {w : List A | w.length ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List A)).subset
    intro w hw
    change w.length ≤ 0 at hw
    simpa using hw
  | succ n ih =>
    have h := ((Set.finite_univ (α := A)).prod ih).image
      (fun p : A × List A => p.1 :: p.2)
    apply (h.insert []).subset
    intro w hw
    cases w with
    | nil => exact Set.mem_insert _ _
    | cons a t =>
      exact Set.mem_insert_of_mem _ ⟨(a,t),⟨Set.mem_univ _, Nat.le_of_succ_le_succ hw⟩,rfl⟩
end Poz
open Finset
namespace Poz
-- S may be infinite (good histories); only capital range is finite.
theorem maxPrinciple {S A : Type*} [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 < p a) (one : ∑ a, p a = 1)
    (C : S → ℝ) (fin : (Set.range C).Finite) (zero : ∃ s, C s = 0)
    (next : S → A → S) (stop : S → Prop) (dead : ∀ s, stop s → C s = 0)
    (reach : ∀ P : S → Prop, (∀ s, stop s → P s) →
      (∀ s, ¬stop s → (∃ a, P (next s a)) → P s) → ∀ s, P s)
    (grow : ∀ s, ¬stop s → 0 < C s → C s ≤ ∑ a, p a * C (next s a)) :
    ∀ s, C s ≤ 0 := by
  obtain ⟨z,hz⟩ := zero
  obtain ⟨m,⟨u,rfl⟩,hm⟩ := Set.exists_max_image (Set.range C) id fin ⟨_,Set.mem_range_self z⟩
  have ub (s : S) : C s ≤ C u := hm _ (Set.mem_range_self s)
  by_cases hu : C u ≤ 0
  · exact fun s => (ub s).trans hu
  have pos := lt_of_not_ge hu
  have strict : ∀ s, C s < C u := by
    apply reach (fun s => C s < C u)
    · intro s hs
      simpa only [dead s hs] using pos
    intro s hs ih
    rcases (ub s).lt_or_eq with h|h
    · exact h
    obtain ⟨a,ha⟩ := ih
    have xpos : 0 < C s := h.symm ▸ pos
    exact lt_of_le_of_lt (grow s hs xpos) (calc
      _ < ∑ b, p b * C u := sum_lt_sum
        (fun b _ => mul_le_mul_of_nonneg_left (ub _) (hp b).le)
        ⟨a,mem_univ _,mul_lt_mul_of_pos_left ha (hp a)⟩
      _ = C u := by rw [← sum_mul,one,one_mul])
  exact (lt_irrefl _ (strict u)).elim
end Poz
open Finset
namespace Poz
lemma triangular {ι : Type*} [Fintype ι] (len marks : ι → ℕ)
    (M : ι → ι → ℝ) (y : ι → ℝ)
    (diag : ∀ i, M i i ≠ 0)
    (shape : ∀ i j, j ≠ i → M i j ≠ 0 →
      len i < len j ∨ (len i = len j ∧ marks j < marks i))
    (kill : ∀ i, ∑ j, M i j * y j = 0) : ∀ i, y i = 0 := by
  classical
  intro u
  by_contra hu
  let s := univ.filter (fun j => y j ≠ 0)
  obtain ⟨v,hv,mx⟩ := s.exists_max_image len ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  let t := s.filter (fun j => len j = len v)
  obtain ⟨i,hi,mn⟩ := t.exists_min_image marks ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨his,hiv⟩ := mem_filter.mp hi
  have E := kill i
  rw [sum_eq_single i] at E
  · exact mul_ne_zero (diag i) (mem_filter.mp his).2 E
  · intro j hj ne
    by_cases h : y j = 0
    · simp [h]
    by_cases e : M i j = 0
    · simp [e]
    have js : j ∈ s := mem_filter.mpr ⟨hj,h⟩
    rcases shape i j ne e with l|⟨l,r⟩
    · exact False.elim (l.not_ge ((mx j js).trans hiv.ge))
    · exact False.elim (r.not_ge (mn j (mem_filter.mpr ⟨js,l.symm.trans hiv⟩)))
  · simp
end Poz
