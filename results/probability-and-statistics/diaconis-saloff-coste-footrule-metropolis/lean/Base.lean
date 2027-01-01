import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset
open scoped BigOperators Classical
namespace Footrule
noncomputable section
abbrev Perm (n:ℕ) := Equiv.Perm (Fin n)
def gap (x y:ℕ):ℕ := (x-y)+(y-x)
def energy {n:ℕ} (σ:Perm n):ℕ := ∑ i:Fin n,gap (σ i).val i.val
def swapPos {n:ℕ} (σ:Perm n) (i j:Fin n):Perm n := (Equiv.swap i j).trans σ
def fixedPrefix {n:ℕ} (m:ℕ) (σ:Perm n):Prop := ∀ i:Fin n,i.val<m → σ i=i

lemma gap_real (x y:ℕ): (gap x y:ℝ)=|(x:ℝ)-(y:ℝ)| := by
  by_cases h:y≤x
  · rw [gap,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · have h':x≤y:=by omega
    rw [gap,Nat.sub_eq_zero_of_le h',zero_add,Nat.cast_sub h',abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h'))]
    linarith
lemma energy_real {n:ℕ} (σ:Perm n):(energy σ:ℝ)=∑ i:Fin n,|((σ i).val:ℝ)-(i.val:ℝ)| := by
  unfold energy
  rw [Nat.cast_sum]
  exact sum_congr rfl fun i _=>gap_real _ _
lemma swap_at_left {n:ℕ} (σ:Perm n) (i j:Fin n):swapPos σ i j i=σ j:=by simp [swapPos]
lemma swap_at_right {n:ℕ} (σ:Perm n) (i j:Fin n):swapPos σ i j j=σ i:=by simp [swapPos]
lemma swap_else {n:ℕ} (σ:Perm n) {i j k:Fin n} (hi:k≠i) (hj:k≠j):swapPos σ i j k=σ k:=by
  simp [swapPos,Equiv.swap_apply_of_ne_of_ne hi hj]
lemma swap_twice {n:ℕ} (σ:Perm n) (i j:Fin n):swapPos (swapPos σ i j) i j=σ := by
  ext k
  simp [swapPos,Equiv.swap_apply_self]
lemma swap_symmetric {n:ℕ} (σ:Perm n) (i j:Fin n):swapPos σ i j=swapPos σ j i:=by rw [swapPos,swapPos,Equiv.swap_comm]
lemma swap_same {n:ℕ} (σ:Perm n) (i:Fin n):swapPos σ i i=σ:=by simp [swapPos]
lemma swap_injective {n:ℕ} (i j:Fin n):Function.Injective (fun σ:Perm n=>swapPos σ i j) := by
  intro a b hab
  have H := congrArg (fun σ=>swapPos σ i j) hab
  simpa only [swap_twice] using H
lemma fixed_mono {n m k:ℕ} {σ:Perm n} (h:fixedPrefix m σ) (hk:k≤m):fixedPrefix k σ:=
  fun i hi=>h i (hi.trans_le hk)
lemma id_fixed (n m:ℕ):fixedPrefix (n:=n) m (Equiv.refl (Fin n)):=fun _ _=>rfl
lemma suffix_value {n m:ℕ} {σ:Perm n} (h:fixedPrefix m σ) {j:Fin n} (hj:m≤j.val):m≤(σ j).val := by
  by_contra! hbad
  have H:σ (σ j)=σ j := h (σ j) hbad
  have hEq:σ j=j := σ.injective H
  rw [hEq] at hbad
  omega
lemma suffix_swap_fixed {n m:ℕ} {σ:Perm n} (h:fixedPrefix m σ) {i j:Fin n} (hi:m≤i.val) (hj:m≤j.val):fixedPrefix m (swapPos σ i j) := by
  intro k hk
  rw [swap_else σ (fun e=>by subst k; omega) (fun e=>by subst k; omega)]
  exact h k hk
lemma swap_not_fixed {n m:ℕ} {σ:Perm n} (h:fixedPrefix m σ) {i j:Fin n} (hi:i.val<m) (hij:i≠j):¬fixedPrefix m (swapPos σ i j) := by
  intro H
  have E:=H i hi
  rw [swap_at_left,←h i hi] at E
  exact hij (σ.injective E.symm)

/-- The energy comparison isolates the two swapped positions. -/
lemma energy_local {n:ℕ} (σ:Perm n) {i j:Fin n} (hij:i≠j):
    energy (swapPos σ i j)+gap (σ i).val i.val+gap (σ j).val j.val =
    energy σ+gap (σ j).val i.val+gap (σ i).val j.val := by
  let S:Finset (Fin n):=(univ.erase i).erase j
  have hi:i∈(univ:Finset (Fin n)):=mem_univ _
  have hj:j∈(univ:Finset (Fin n)).erase i:=mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have H (τ:Perm n):energy τ = (∑ k∈S,gap (τ k).val k.val)+gap (τ j).val j.val+gap (τ i).val i.val := by
    unfold energy S
    rw [sum_erase_add _ _ hj,sum_erase_add _ _ hi]
  have hs : ∑ k∈S,gap (swapPos σ i j k).val k.val = ∑ k∈S,gap (σ k).val k.val := by
    apply sum_congr rfl
    intro k hk
    have Hk:=mem_erase.mp hk
    rw [swap_else σ (mem_erase.mp Hk.2).1 Hk.1]
  rw [H (swapPos σ i j),H σ,hs,swap_at_left,swap_at_right]
  omega

lemma energy_inside {n m:ℕ} {σ:Perm n} (h:fixedPrefix m σ) {i j:Fin n}
    (hi:i.val<j.val) (hj:j.val<m): energy (swapPos σ i j)=energy σ+2*(j.val-i.val) := by
  have hne:i≠j:=fun e=>by subst j; omega
  have H:=energy_local σ hne
  rw [h i (hi.trans hj),h j hj] at H
  unfold gap at H
  omega
lemma energy_cross {n m:ℕ} {σ:Perm n} (h:fixedPrefix m σ) {i j:Fin n}
    (hi:i.val<m) (hj:m≤j.val):
    energy (swapPos σ i j)=energy σ+2*(min (σ j).val j.val-i.val) := by
  have hne:i≠j:=fun e=>by subst j; omega
  have hv:=suffix_value h hj
  have H:=energy_local σ hne
  rw [h i hi] at H
  unfold gap at H
  rcases le_total (σ j).val j.val with hV|hV
  · rw [min_eq_left hV]
    omega
  · rw [min_eq_right hV]
    omega

#print axioms energy_real
#print axioms swap_twice
#print axioms suffix_value
#print axioms energy_local
#print axioms energy_inside
#print axioms energy_cross
end
end Footrule
