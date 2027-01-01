import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy

def pref (z : ℕ→ℝ) (k : ℕ) : ℝ := ∑ i∈range (k+1),z i
def delta (α : ℕ→ℝ) (k : ℕ) : ℝ := α k-α (k+1)
def signed (W : ℕ→ℝ) (k : ℕ) : ℝ := (-1:ℝ)^k*W k

lemma sum_delta (α : ℕ→ℝ) (R : ℕ) : ∑ k∈range R,delta α k = α 0-α R := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_range_succ,ih]; unfold delta; ring

lemma summation_parts (z α : ℕ→ℝ) (R : ℕ) :
    ∑ i∈range R,z i*α i = (∑ k∈range R,delta α k*pref z k) + α R*(∑ i∈range R,z i) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ,ih,sum_range_succ (f:=fun k=>delta α k*pref z k),sum_range_succ]
    unfold delta pref
    rw [sum_range_succ (f:=z)]
    ring
lemma summation_parts_zero {z α : ℕ→ℝ} {R : ℕ} (h : α R=0) :
    ∑ i∈range R,z i*α i = ∑ k∈range R,delta α k*pref z k := by
  rw [summation_parts,h,zero_mul,add_zero]

lemma convex_abs {γ s : ℕ→ℝ} {R : ℕ} {M : ℝ}
    (hγ : ∀ i<R,0≤γ i) (h1 : ∑ i∈range R,γ i=1) (hs : ∀ i<R,|s i|≤M) :
    |∑ i∈range R,γ i*s i|≤M := by
  calc
    |∑ i∈range R,γ i*s i| ≤ ∑ i∈range R,|γ i*s i| := abs_sum_le_sum_abs _ _
    _ = ∑ i∈range R,γ i*|s i| := by
      apply sum_congr rfl; intro i hi; rw [abs_mul,abs_of_nonneg (hγ i (mem_range.mp hi))]
    _ ≤ ∑ i∈range R,γ i*M := sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hs i (mem_range.mp hi)) (hγ i (mem_range.mp hi))
    _ = M := by rw [←sum_mul,h1,one_mul]

-- If a convex combination attains the largest absolute value, all positive
-- coefficients lie on extreme terms having one common sign.
lemma linear_equality {γ s : ℕ→ℝ} {R : ℕ} {M : ℝ}
    (hγ : ∀ i<R,0≤γ i) (h1 : ∑ i∈range R,γ i=1) (hs : ∀ i<R,s i≤M)
    (he : ∑ i∈range R,γ i*s i=M) : ∀ i<R,0<γ i→s i=M := by
  have hz : ∑ i∈range R,γ i*(M-s i)=0 := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,h1,one_mul,he,sub_self]
  have hn : ∀ i∈range R,0≤γ i*(M-s i) :=
    fun i hi=>mul_nonneg (hγ i (mem_range.mp hi)) (sub_nonneg.mpr (hs i (mem_range.mp hi)))
  intro i hi hpos
  have H := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_range.mpr hi)
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hpos.ne') |>.symm
lemma convex_abs_equality {γ s : ℕ→ℝ} {R : ℕ} {M : ℝ}
    (hγ : ∀ i<R,0≤γ i) (h1 : ∑ i∈range R,γ i=1) (hs : ∀ i<R,|s i|≤M) :
    |∑ i∈range R,γ i*s i|=M ↔ ∃ σ : ℝ,(σ=1 ∨ σ= -1) ∧ ∀ i<R,0<γ i→s i=σ*M := by
  constructor
  · intro he
    by_cases h : 0≤∑ i∈range R,γ i*s i
    · rw [abs_of_nonneg h] at he
      exact ⟨1,Or.inl rfl,fun i hi hp=>by simpa using linear_equality hγ h1 (fun k hk=>(le_abs_self _).trans (hs k hk)) he i hi hp⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at he
      have he' : ∑ i∈range R,γ i*(-s i)=M := by simp_rw [mul_neg,sum_neg_distrib]; exact he
      refine ⟨-1,Or.inr rfl,?_⟩
      intro i hi hp
      have hh := linear_equality hγ h1 (s:=fun i=>-s i) (fun k hk=>(neg_le_abs _).trans (hs k hk)) he' i hi hp
      linarith
  · rintro ⟨σ,hσ,hE⟩
    have he : ∑ i∈range R,γ i*s i=σ*M := by
      calc
        _ = ∑ i∈range R,γ i*(σ*M) := by
          apply sum_congr rfl
          intro i hi
          by_cases h : γ i=0
          · simp [h]
          · rw [hE i (mem_range.mp hi) (lt_of_le_of_ne (hγ i (mem_range.mp hi)) (Ne.symm h))]
        _ = σ*M := by rw [←sum_mul,h1,one_mul]
    have hM : 0≤M := by
      obtain ⟨i,hi,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i∈range R,γ i≠0 by rw [h1]; norm_num)
      exact (abs_nonneg _).trans (hs i (mem_range.mp hi))
    rw [he]
    rcases hσ with rfl|rfl <;> simp [abs_of_nonneg hM]

lemma delta_nonneg {α : ℕ→ℝ} {R : ℕ} (hm : ∀ i<R,α (i+1)≤α i) :
    ∀ i<R,0≤delta α i := fun i hi=>sub_nonneg.mpr (hm i hi)
lemma delta_sum_one {α : ℕ→ℝ} {R : ℕ} (h0 : α 0=1) (hR : α R=0) :
    ∑ i∈range R,delta α i=1 := by rw [sum_delta,h0,hR,sub_zero]

lemma unique_weight_step {α : ℕ→ℝ} {R k : ℕ} (hk : k<R) (h0 : α 0=1) (hR : α R=0)
    (hm : ∀ i<R,α (i+1)≤α i) (hU : ∀ i<R,0<delta α i→i=k) :
    ∀ i≤R,α i=if i≤k then 1 else 0 := by
  have hi0 : ∀ i<R,i≠k→delta α i=0 := by
    intro i hi hne
    have H := delta_nonneg hm i hi
    by_contra hn
    exact hne (hU i hi (lt_of_le_of_ne H (Ne.symm hn)))
  have hk1 : delta α k=1 := by
    have H := delta_sum_one h0 hR
    rw [Finset.sum_eq_single k (fun i hi hne=>hi0 i (mem_range.mp hi) hne) (fun h=>False.elim (h (mem_range.mpr hk)))] at H
    exact H
  intro i; induction i with
  | zero => intro _; simp [h0]
  | succ i ih =>
    intro hi
    have H := ih (by omega)
    by_cases he : i=k
    · subst i; unfold delta at hk1
      rw [if_pos le_rfl] at H
      rw [if_neg (by omega)]; linarith
    · have hδ := hi0 i (by omega) he
      unfold delta at hδ
      have hiff : i+1≤k ↔ i≤k := by omega
      by_cases hle : i≤k
      · rw [if_pos hle] at H; rw [if_pos (hiff.mpr hle)]; exact (sub_eq_zero.mp hδ).symm.trans H
      · rw [if_neg hle] at H; rw [if_neg (fun h=>hle (hiff.mp h))]; exact (sub_eq_zero.mp hδ).symm.trans H

end Readdy
