import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def weight (j : ℕ) : ℝ := (1/2)^j
lemma weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity
lemma weight_le (j : ℕ) : weight j ≤ 1 := by unfold weight; exact pow_le_one₀ (by norm_num) (by norm_num)
lemma weight_sum (k : ℕ) : (∑ j : Fin k, weight j.val) ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have h : (∑ j : Fin k, weight j.succ.val) = (1/2:ℝ) * ∑ j : Fin k, weight j.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [weight, pow_succ, mul_comm]
    rw [h]
    norm_num [weight] at *
    linarith
def coord (e : I → H) (x : H) (i : I) := inner ℝ x (e i)
def F (e : I → H) {k : ℕ} (u : Fin k ↪ I) (x : H) : ℝ :=
  ∑ j : Fin k, weight j.val * coord e x (u j)
lemma coord_add (e : I → H) (x y : H) (i : I) :
    coord e (x+y) i = coord e x i + coord e y i := by simp [coord, inner_add_left]
lemma coord_sub (e : I → H) (x y : H) (i : I) :
    coord e (x-y) i = coord e x i - coord e y i := by simp [coord, inner_sub_left]
lemma coord_smul (e : I → H) (a : ℝ) (x : H) (i : I) :
    coord e (a • x) i = a * coord e x i := by simp [coord, real_inner_smul_left]
lemma F_add (e : I → H) {k : ℕ} (u : Fin k ↪ I) (x y : H) :
    F e u (x+y) = F e u x + F e u y := by
  simp [F, coord_add, mul_add, Finset.sum_add_distrib]
lemma F_sub (e : I → H) {k : ℕ} (u : Fin k ↪ I) (x y : H) :
    F e u (x-y) = F e u x - F e u y := by
  simp [F, coord_sub, mul_sub, Finset.sum_sub_distrib]
lemma F_smul (e : I → H) {k : ℕ} (u : Fin k ↪ I) (a : ℝ) (x : H) :
    F e u (a • x) = a * F e u x := by
  simp [F, coord_smul, Finset.mul_sum, mul_left_comm]
lemma F_neg (e : I → H) {k : ℕ} (u : Fin k ↪ I) (x : H) :
    F e u (-x) = -F e u x := by simp [F, coord, inner_neg_left, Finset.sum_neg_distrib]
lemma coord_bound {e : I → H} (he : Orthonormal ℝ e) (x : H) (i : I) :
    |coord e x i| ≤ ‖x‖ := by
  simpa [coord, he.norm_eq_one i] using abs_real_inner_le_norm x (e i)
lemma F_bound {e : I → H} (he : Orthonormal ℝ e) {k : ℕ} (u : Fin k ↪ I) (x : H) :
    |F e u x| ≤ 2 * ‖x‖ := by
  calc
    |F e u x| ≤ ∑ j : Fin k, |weight j.val * coord e x (u j)| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, weight j.val * ‖x‖ := by
      gcongr with j
      rw [abs_mul, abs_of_pos (weight_pos _)]
      exact mul_le_mul_of_nonneg_left (coord_bound he x _) (weight_pos _).le
    _ = (∑ j : Fin k, weight j.val) * ‖x‖ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_sum k) (norm_nonneg _)
def values (e : I → H) (x : H) : Set ℝ := {r | ∃ (k : ℕ) (u : Fin k ↪ I), F e u x = r}
def Wt (e : I → H) (x : H) := sSup (values e x)
lemma zero_values (e : I → H) (x : H) : 0 ∈ values e x := by
  refine ⟨0, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, ?_⟩
  simp [F]
lemma values_bdd {e : I → H} (he : Orthonormal ℝ e) (x : H) :
    BddAbove (values e x) := by
  use 2 * ‖x‖
  rintro r ⟨k,u,rfl⟩
  exact (le_abs_self _).trans (F_bound he u x)
lemma F_le_W {e : I → H} (he : Orthonormal ℝ e) {k : ℕ} (u : Fin k ↪ I) (x : H) :
    F e u x ≤ Wt e x := le_csSup (values_bdd he x) ⟨k,u,rfl⟩
lemma W_nonneg {e : I → H} (he : Orthonormal ℝ e) (x : H) :
    0 ≤ Wt e x := le_csSup (values_bdd he x) (zero_values e x)
lemma W_le (e : I → H) (x : H) {b : ℝ} (h : ∀ (k : ℕ) (u : Fin k ↪ I), F e u x ≤ b) :
    Wt e x ≤ b := by
  apply csSup_le ⟨0, zero_values e x⟩
  rintro r ⟨k,u,rfl⟩
  exact h k u
lemma W_bound {e : I → H} (he : Orthonormal ℝ e) (x : H) :
    Wt e x ≤ 2 * ‖x‖ := W_le e x (fun _ u => (le_abs_self _).trans (F_bound he u x))
lemma near_W {e : I → H} {x : H} {s : ℝ} (hs : s < Wt e x) :
    ∃ (k : ℕ) (u : Fin k ↪ I), s < F e u x := by
  by_contra! h
  exact (not_lt_of_ge (W_le e x h)) hs
lemma W_add {e : I → H} (he : Orthonormal ℝ e) (x y : H) :
    Wt e (x+y) ≤ Wt e x + Wt e y := by
  apply W_le
  intro k u
  rw [F_add]
  exact add_le_add (F_le_W he u x) (F_le_W he u y)
lemma W_smul_nonneg {e : I → H} (he : Orthonormal ℝ e) {a : ℝ} (ha : 0 ≤ a) (x : H) :
    Wt e (a • x) = a * Wt e x := by
  apply le_antisymm
  · apply W_le
    intro k u; rw [F_smul]
    exact mul_le_mul_of_nonneg_left (F_le_W he u x) ha
  · rcases ha.eq_or_lt with h|h
    · have hz : Wt e (0 : H) = 0 := le_antisymm (W_le e _ (by simp [F,coord])) (W_nonneg he _)
      simp [← h, hz]
    · have h' : Wt e x ≤ Wt e (a • x) / a := by
        apply W_le
        intro k u
        apply (le_div_iff₀ h).2
        rw [mul_comm, ← F_smul]
        exact F_le_W he u _
      rw [mul_comm]; exact (le_div_iff₀ h).mp h'
def N (e : I → H) (p : H × ℝ) :=
  max (max (‖p.1‖ / 2) |p.2|) (max (Wt e p.1 - p.2) (Wt e (-p.1) + p.2))
lemma N_le_iff {e : I → H} (he : Orthonormal ℝ e) (p : H × ℝ) (r : ℝ) :
    N e p ≤ r ↔ ‖p.1‖/2 ≤ r ∧ |p.2| ≤ r ∧
      (∀ (k : ℕ) (u : Fin k ↪ I), F e u p.1 - p.2 ≤ r) ∧
      (∀ (k : ℕ) (u : Fin k ↪ I), -F e u p.1 + p.2 ≤ r) := by
  simp only [N, max_le_iff]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    refine ⟨h1,h2,?_,?_⟩
    · intro k u; linarith [F_le_W he u p.1]
    · intro k u; linarith [F_le_W he u (-p.1), F_neg e u p.1]
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨⟨h1,h2⟩,?_,?_⟩
    · have h : Wt e p.1 ≤ r+p.2 := W_le e _ (fun k u => by linarith [h3 k u])
      linarith
    · have h : Wt e (-p.1) ≤ r-p.2 := W_le e _ (fun k u => by rw [F_neg]; linarith [h4 k u])
      linarith
end MP
