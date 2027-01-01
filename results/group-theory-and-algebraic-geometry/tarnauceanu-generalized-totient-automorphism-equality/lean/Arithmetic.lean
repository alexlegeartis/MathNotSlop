import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
noncomputable section
namespace T13
open Nat
def Strict (m E : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ E → E.factorization p < m.factorization p

lemma fac_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (d : a ∣ b) (p : ℕ) :
    a.factorization p ≤ b.factorization p :=
  (Nat.factorization_le_iff_dvd ha hb).2 d p

lemma fac_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a.lcm b).factorization p = max (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_lcm ha hb]
  rfl

lemma strict_forces_full {m E a b : ℕ} (hm : m ≠ 0) (hE : E ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : a ∣ m) (he : b ∣ E)
    (S : Strict m E) (L : a.lcm b = m) : a = m := by
  apply dvd_antisymm hd
  apply (Nat.factorization_le_iff_dvd hm ha).1
  intro p
  have K : max (a.factorization p) (b.factorization p) = m.factorization p := by
    rw [← fac_lcm ha hb, L]
  by_cases P : p.Prime
  · by_cases PE : p ∣ E
    · have hlt : b.factorization p < m.factorization p :=
        (fac_le hb hE he p).trans_lt (S p P PE)
      omega
    · have hz := Nat.factorization_eq_zero_of_not_dvd (mt (fun db => dvd_trans db he) PE)
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ P]

lemma missing_prime {m E : ℕ} (hm : m ≠ 0) (hE : E ≠ 0) (hd : E ∣ m)
    (S : ¬ Strict m E) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 0 < E.factorization p ∧
      E.factorization p = m.factorization p := by
  unfold Strict at S
  push Not at S
  obtain ⟨p,hp,hPE,he⟩ := S
  exact ⟨p,hp,dvd_trans hPE hd,hp.factorization_pos_of_dvd hE hPE,
    le_antisymm (fac_le hE hm hd p) he⟩

-- Adapted from the VI-1732 supplied arithmetic lemma; exact proof replayed here.
theorem dropPrime {p m t : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hd : p ∣ m) (ht : t ∣ m) (he : t.factorization p = m.factorization p) :
    m / p < m ∧ Nat.lcm (m / p) t = m := by
  have ha := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
  have hb := Nat.pos_of_dvd_of_pos ht hm
  refine ⟨Nat.div_lt_self hm hp.one_lt, Nat.dvd_antisymm
    (Nat.lcm_dvd (Nat.div_dvd_of_dvd hd) ht) ?_⟩
  apply (Nat.factorization_le_iff_dvd hm.ne' (Nat.lcm_ne_zero ha.ne' hb.ne')).mp
  rw [Nat.factorization_lcm ha.ne' hb.ne', Nat.factorization_div hd]
  intro q
  by_cases h : p = q
  · subst q
    exact he.ge.trans (show t.factorization p ≤ _ from
      (le_sup_right : t.factorization ≤ (m.factorization - p.factorization) ⊔ t.factorization) p)
  · have hz : p.factorization q = 0 := by
      by_contra hn
      exact h (hp.eq_of_factorization_pos hn)
    apply le_trans _ ((le_sup_left : (m.factorization - p.factorization) ≤
      (m.factorization - p.factorization) ⊔ t.factorization) q)
    simp [hz]
end T13
