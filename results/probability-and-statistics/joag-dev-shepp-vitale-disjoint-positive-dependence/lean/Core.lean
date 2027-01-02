import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Joag
open Finset
abbrev Ω := Fin 4 → Bool
def code (x : Ω) : ℕ :=
  (if x 0 then 8 else 0)+(if x 1 then 4 else 0)+(if x 2 then 2 else 0)+(if x 3 then 1 else 0)
/-- Numerators in lexicographic order, common denominator 11. -/
def w (x : Ω) : ℕ :=
  match code x with
  | 0 => 2
  | 2 | 5 | 7 | 9 | 10 | 12 => 1
  | 15 => 3
  | _ => 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem total : ∑ x : Ω, w x = 11 := by decide +kernel
def mass (E : Ω → Bool) : ℕ := ∑ x : Ω, if E x then w x else 0
noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0
noncomputable def X (i : Fin 4) (x : Ω) : ℝ := bit (x i)
noncomputable def ind (E : Ω → Bool) (x : Ω) : ℝ := bit (E x)
lemma bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]
lemma bit_mono : Monotone bit := by
  intro a b h
  cases a <;> cases b <;> norm_num [bit]
  exact False.elim ((by decide : ¬ (true : Bool) ≤ false) h)
lemma X_mono (i : Fin 4) : Monotone (X i) :=
  fun _ _ h => bit_mono (h i)
noncomputable def M (f : Ω → ℝ) : ℝ := ∑ x : Ω, (w x : ℝ) * f x
/-- 121 times the normalized covariance. -/
noncomputable def C (f g : Ω → ℝ) : ℝ := 11 * M (fun x => f x * g x) - M f * M g
lemma total_real : ∑ x : Ω, (w x : ℝ) = 11 := by exact_mod_cast total
lemma M_const (c : ℝ) : M (fun _ => c) = 11*c := by
  rw [M, ←Finset.sum_mul, total_real]
lemma M_add (f g : Ω → ℝ) : M (fun x => f x + g x)=M f+M g := by
  simp only [M,mul_add,Finset.sum_add_distrib]
lemma M_scale (a : ℝ) (f : Ω → ℝ) : M (fun x => a * f x) = a * M f := by
  unfold M
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring
lemma M_ind (E : Ω → Bool) : M (ind E) = (mass E : ℝ) := by
  simp only [M,mass,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  cases h:E x <;> simp [ind,bit,h]
lemma C_symm (f g : Ω → ℝ) : C f g = C g f := by
  unfold C
  simp only [mul_comm]
lemma C_add (f g h : Ω → ℝ) : C (fun x => f x + g x) h = C f h + C g h := by
  unfold C
  simp only [add_mul,M_add]
  ring
lemma C_scale (a : ℝ) (f h : Ω → ℝ) : C (fun x => a * f x) h = a * C f h := by
  unfold C
  simp only [mul_assoc,M_scale]
  ring
lemma C_const (a : ℝ) (f : Ω → ℝ) : C (fun _ => a) f = 0 := by
  unfold C
  rw [M_const,M_scale]
  ring
lemma C_ind (E F : Ω → Bool) : C (ind E) (ind F) =
    11 * (mass (fun x => E x && F x) : ℝ) - (mass E : ℝ)*(mass F : ℝ) := by
  have H : (fun x => ind E x * ind F x) = ind (fun x => E x && F x) := by
    funext x
    cases e:E x <;> cases f:F x <;> simp [ind,bit,e,f]
  simp only [C,H,M_ind]
/-- Actual dependence on the selected coordinates, allowing unused coordinates. -/
def Depends (s : Finset (Fin 4)) (f : Ω → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y
lemma Depends.mono {s t : Finset (Fin 4)} {f : Ω → ℝ} (h : Depends s f) (ht : s⊆t) : Depends t f :=
  fun x y hxy => h x y (fun i hi => hxy i (ht hi))
end Joag
