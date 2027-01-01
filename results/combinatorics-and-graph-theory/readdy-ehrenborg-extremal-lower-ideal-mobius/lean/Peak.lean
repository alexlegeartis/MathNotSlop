import Difference
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.SuccPred

noncomputable section
open Finset Set
open scoped BigOperators
namespace Readdy

def cutoff (r n : ℕ) : ℕ := ⌈(((r:ℝ)-1)*(n:ℝ))/(2*(r:ℝ)-1)⌉₊
lemma cutoff_lt_iff {r n k : ℕ} (hr : 2≤r) : k<cutoff r n ↔ (2*r-1)*k<(r-1)*n := by
  have hr' : 1<(r:ℝ) := by exact_mod_cast (show 1<r by omega)
  unfold cutoff
  rw [Nat.lt_ceil,lt_div_iff₀ (by linarith : 0<2*(r:ℝ)-1)]
  have he : (((2*r-1)*k:ℕ):ℝ)=(k:ℝ)*(2*(r:ℝ)-1) := by
    push_cast [Nat.cast_sub (by omega : 1≤2*r)]
    ring
  have hf : (((r-1)*n:ℕ):ℝ)=((r:ℝ)-1)*(n:ℝ) := by push_cast [Nat.cast_sub (by omega : 1≤r)]; rfl
  rw [←he,←hf,Nat.cast_lt]
lemma cutoff_bounds {r n : ℕ} (hr : 2≤r) (hn : 0<n) : 1≤cutoff r n ∧ cutoff r n≤n := by
  refine ⟨?_,?_⟩
  · apply Nat.succ_le_of_lt
    rw [cutoff_lt_iff hr]
    simp [Nat.mul_pos (by omega : 0<r-1) hn]
  · by_contra! h
    have H := (cutoff_lt_iff hr).mp h
    have H' : (r-1)*n≤(2*r-1)*n := Nat.mul_le_mul_right _ (by omega)
    exact (not_lt_of_ge H') H
lemma cutoff_inc {r n : ℕ} (hr : 2≤r) (hn : 0<n) : StrictMonoOn (B (r:ℝ) n) (Set.Icc 1 (cutoff r n)) := by
  apply strictMonoOn_of_lt_add_one ordConnected_Icc
  intro k _ hk hks
  have hk':=Set.mem_Icc.mp hk
  have hks':=Set.mem_Icc.mp hks
  have hkb : k<cutoff r n := by omega
  have hkn : k<n := hkb.trans_le (cutoff_bounds hr hn).2
  exact (diff_pos_neg hr (by omega) hkn).1 ((cutoff_lt_iff hr).mp hkb)
lemma cutoff_dec {r n : ℕ} (hr : 2≤r) (hn : 0<n) : StrictAntiOn (B (r:ℝ) n) (Set.Icc (cutoff r n) n) := by
  apply strictAntiOn_of_add_one_lt ordConnected_Icc
  intro k _ hk hks
  have hk':=Set.mem_Icc.mp hk
  have hks':=Set.mem_Icc.mp hks
  have hkn : k<n := by omega
  have hk0 : 0<k := lt_of_lt_of_le (by exact (cutoff_bounds hr hn).1) hk.1
  have H : (r-1)*n≤(2*r-1)*k := by
    by_contra! H
    exact (not_lt_of_ge hk.1) ((cutoff_lt_iff hr).mpr H)
  exact (diff_pos_neg hr hk0 hkn).2 H

theorem cutoff_unique_nonempty {r n k : ℕ} (hr : 2≤r) (hn : 0<n) (hk0 : 1≤k) (hk : k≤n)
    (hne : k≠cutoff r n) : B (r:ℝ) n k<B (r:ℝ) n (cutoff r n) := by
  have hcb := cutoff_bounds hr hn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact cutoff_inc hr hn ⟨hk0,hlt.le⟩ ⟨hcb.1,le_rfl⟩ hlt
  · exact cutoff_dec hr hn ⟨le_rfl,hcb.2⟩ ⟨hgt.le,hk⟩ hgt
lemma B1_gt_B0 {r n : ℕ} (hr : 2≤r) (hn : 0<n) (hex : ¬(r=2 ∧ n=1)) : B (r:ℝ) n 0 < B (r:ℝ) n 1 := by
  rw [B_zero,B_first]
  have hr' : (2:ℝ)≤(r:ℝ) := by exact_mod_cast hr
  by_cases h : r=2
  · subst r
    have h2 : 1<n := by omega
    have H := pow_lt_pow_right₀ (show (1:ℝ)<(2:ℕ) by norm_num) h2
    norm_num at H ⊢; linarith
  · have H : (2:ℝ)<(r:ℝ) := by exact_mod_cast (show 2<r by omega)
    have hp : (r:ℝ)^1≤(r:ℝ)^n := pow_le_pow_right₀ (by linarith) hn
    rw [pow_one] at hp; linarith
@[simp] lemma cutoff_exception : cutoff 2 1=1 := by
  unfold cutoff
  apply le_antisymm
  · rw [Nat.ceil_le]; norm_num
  · apply Nat.succ_le_of_lt; rw [Nat.lt_ceil]; norm_num

-- All proper lower-prefix absolute values, including the bottom-only ideal.
-- The sole tied case is (r,n,k)=(2,1,0); the nonempty prefix remains unique.
theorem B_peak {r n k : ℕ} (hr : 2≤r) (hn : 0<n) (hk : k≤n) :
    B (r:ℝ) n k≤B (r:ℝ) n (cutoff r n) ∧
      (B (r:ℝ) n k=B (r:ℝ) n (cutoff r n) ↔ k=cutoff r n ∨ (r=2 ∧ n=1 ∧ k=0)) := by
  have hcb := cutoff_bounds hr hn
  by_cases hk0 : k=0
  · subst k
    by_cases h : r=2 ∧ n=1
    · obtain ⟨rfl,rfl⟩:=h
      rw [cutoff_exception,B_zero,B_first]
      norm_num
    · have hlt : B (r:ℝ) n 0<B (r:ℝ) n (cutoff r n) := by
        by_cases he : cutoff r n=1
        · rw [he]; exact B1_gt_B0 hr hn h
        · exact (B1_gt_B0 hr hn h).trans (cutoff_unique_nonempty hr hn le_rfl hn (Ne.symm he))
      exact ⟨hlt.le,⟨fun h=>False.elim (hlt.ne h),fun h'=>False.elim (h'.elim (fun h''=>by omega) (fun h''=>h ⟨h''.1,h''.2.1⟩))⟩⟩
  · by_cases he : k=cutoff r n
    · simp [he]
    · have hlt := cutoff_unique_nonempty hr hn (by omega) hk he
      exact ⟨hlt.le,⟨fun h=>False.elim (hlt.ne h),fun h=>False.elim (h.elim he (fun h=>hk0 h.2.2))⟩⟩
lemma prefix_exception_signs : pref (signed (cubicalWeights 2 1)) 0 = 1 ∧
    pref (signed (cubicalWeights 2 1)) 1 = -1 := by
  rw [signed_prefix_B 2 (show 0≤1 by omega),signed_prefix_B 2 (show 1≤1 by omega),B_zero,B_first]
  norm_num

end Readdy
