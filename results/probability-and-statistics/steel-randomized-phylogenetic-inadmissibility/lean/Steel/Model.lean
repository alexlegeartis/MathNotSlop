import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three labelled unrooted binary quartets, with one common vector of five
edge parameters across all sites. Branch lengths are in Poisson resampling units. -/

noncomputable section
namespace Steel

inductive Tree where
  | A | B | C
  deriving DecidableEq

open Steel.Tree
instance : Fintype Tree := ⟨{A, B, C}, by rintro (_|_|_) <;> simp⟩
instance : Nonempty Tree := ⟨A⟩

abbrev State := Fin 4
abbrev Site := State × State × State × State
abbrev Edges := Fin 5 → ℝ

/-- Put the two cherries first and last. Pendant parameters are indexed in
this order, followed by the central parameter. -/
def order : Tree → Site → Site
  | A, x => x
  | B, (a, b, c, d) => (a, c, b, d)
  | C, (a, b, c, d) => (a, d, c, b)

/-- Probability of copying the parent, with uniform resampling otherwise. -/
def Legal (p : Edges) : Prop := ∀ i, 0 < p i ∧ p i < 1

theorem legal_iff (p : Edges) :
    Legal p ↔ ∃ l : Edges, (∀ i, 0 < l i) ∧ p = fun i => Real.exp (-l i) := by
  constructor
  · intro h
    refine ⟨fun i => - Real.log (p i), fun i => neg_pos.mpr (Real.log_neg (h i).1 (h i).2), ?_⟩
    exact funext fun i => by simp [Real.exp_log (h i).1]
  · rintro ⟨l, hl, rfl⟩ i
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hl i))⟩

theorem half_legal : Legal (fun _ => 1 / 2) := by intro i; norm_num

def step (r : ℝ) (i j : State) := (1 - r) / 4 + if i = j then r else 0

/-- Uniform root at the first internal vertex, summed over both internal states. -/
def prob (t : Tree) (p : Edges) (s : Site) : ℝ :=
  let x := order t s
  ∑ i : State, ∑ j : State,
    1 / 4 * step (p 4) i j * step (p 0) i x.1 * step (p 1) i x.2.1 *
      step (p 2) j x.2.2.1 * step (p 3) j x.2.2.2

theorem prob_pos (t : Tree) {p : Edges} (hp : Legal p) (s : Site) :
    0 < prob t p s := by
  have h (k) (i j : State) : 0 < step (p k) i j := by
    have h₁ := sub_pos.mpr (hp k).2
    have h₂ := (hp k).1
    unfold step
    split <;> positivity
  unfold prob
  refine Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => ?_)
    Finset.univ_nonempty) Finset.univ_nonempty
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (h 4 i j))
    (h 0 i _)) (h 1 i _)) (h 2 j _)) (h 3 j _)

@[simp] theorem sum_step (r : ℝ) (i : State) : ∑ j, step r i j = 1 := by
  simp [step, Finset.sum_add_distrib, State]
  ring

theorem sum_prob (t : Tree) (p : Edges) : ∑ s, prob t p s = 1 := by
  have inv : Function.Involutive (order t) := by intro x; cases t <;> rfl
  rw [Fintype.sum_equiv (inv.toPerm) (prob t p) (prob A p) (fun _ => rfl)]
  unfold prob
  simp only [order]
  rw [Finset.sum_comm]
  simp_rw [show ∀ f : Site → State → ℝ, ∑ x, ∑ j, f x j = ∑ j, ∑ x, f x j from
    fun _ => Finset.sum_comm]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, sum_step, mul_one]
  norm_num [State]

/-- An ordered alignment of length n + 2, split after its first two sites. -/
abbrev Sample (n : ℕ) := Site × Site × (Fin n → Site)

variable {n : ℕ}

def likelihood (t : Tree) (p : Edges) (x : Sample n) : ℝ :=
  prob t p x.1 * prob t p x.2.1 * ∏ i, prob t p (x.2.2 i)

/-- The split representation of samples is bijective with ordered alignments. -/
def sites : Sample n ≃ (Fin (n + 2) → Site) :=
  ((Equiv.refl Site).prodCongr (Fin.consEquiv fun _ : Fin (n + 1) => Site)).trans
    (Fin.consEquiv fun _ => Site)

theorem likelihood_eq (t : Tree) (p : Edges) (x : Sample n) :
    likelihood t p x = ∏ i, prob t p (sites x i) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [sites, likelihood, Fin.consEquiv_apply, mul_assoc]

theorem likelihood_pos (t : Tree) {p : Edges} (hp : Legal p) (x : Sample n) :
    0 < likelihood t p x :=
  mul_pos (mul_pos (prob_pos t hp _) (prob_pos t hp _))
    (Finset.prod_pos fun _ _ => prob_pos t hp _)

theorem sum_likelihood (t : Tree) (p : Edges) : ∑ x : Sample n, likelihood t p x = 1 := by
  have h : (∑ z : Fin n → Site, ∏ i, prob t p (z i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Site) (fun _ => prob t p)]
    simp [sum_prob]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := Site) (α₂ := Fin n → Site), likelihood,
    ← Finset.mul_sum, h, mul_one, sum_prob]

/-- The profile is the supremum over positive finite fitted lengths. -/
def profile (x : Sample n) (t : Tree) : ℝ :=
  sSup ((fun p => likelihood t p x) '' {p | Legal p})

theorem profile_isLUB (x : Sample n) (t : Tree) :
    IsLUB ((fun p => likelihood t p x) '' {p | Legal p}) (profile x t) := by
  apply isLUB_csSup
  · exact ⟨_, _, half_legal, rfl⟩
  · refine ⟨1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [← sum_likelihood (n := n) t p]
    exact Finset.single_le_sum (fun y _ => (likelihood_pos t hp y).le) (Finset.mem_univ x)

end Steel
