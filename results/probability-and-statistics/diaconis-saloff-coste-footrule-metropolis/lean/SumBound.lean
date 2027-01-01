import Base
import Geometric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
open scoped BigOperators Classical
namespace Footrule
noncomputable section

def pre (n m:ℕ):Finset (Fin n):=univ.filter (fun i=>i.val<m)
def suf (n m:ℕ):Finset (Fin n):=univ.filter (fun j=>m≤j.val)
lemma mem_pre {n m:ℕ} {i:Fin n}:i∈pre n m↔i.val<m:=by simp [pre]
lemma mem_suf {n m:ℕ} {j:Fin n}:j∈suf n m↔m≤j.val:=by simp [suf]
lemma pre_card_le (n m:ℕ):(pre n m).card≤m:=by
  have H:(pre n m).image Fin.val⊆range m:=by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
    exact mem_range.mpr (mem_pre.mp hi)
  have Hc:=card_le_card H
  rw [card_image_of_injective _ Fin.val_injective,card_range] at Hc
  exact Hc

def insideTerm {n:ℕ} (r:ℝ) (m:ℕ) (i j:Fin n):ℝ :=
  if i.val<m ∧ j.val<m ∧ i.val<j.val then r^(j.val-i.val) else 0
def crossTerm {n:ℕ} (r:ℝ) (m:ℕ) (i j:Fin n):ℝ :=
  if i.val<m ∧ m≤j.val then r^(j.val-i.val) else 0
lemma insideTerm_nonneg {n m:ℕ} {r:ℝ} (hr:0≤r) (i j:Fin n):0≤insideTerm r m i j:=by
  unfold insideTerm; split_ifs; exacts [pow_nonneg hr _,le_rfl]
lemma crossTerm_nonneg {n m:ℕ} {r:ℝ} (hr:0≤r) (i j:Fin n):0≤crossTerm r m i j:=by
  unfold crossTerm; split_ifs; exacts [pow_nonneg hr _,le_rfl]

lemma inside_row {n m:ℕ} {r:ℝ} (hr:0≤r) (h1:r<1) (i:Fin n):
    ∑ j:Fin n,insideTerm r m i j ≤ if i.val<m then r/(1-r) else 0 := by
  by_cases hi:i.val<m
  · let J:= (pre n m).filter (fun j=>i.val<j.val)
    let e := fun j:Fin n=>j.val-(i.val+1)
    have he : Set.InjOn e ↑J:=by
      intro a ha b hb hab
      have ha':i.val<a.val:=(mem_filter.mp ha).2
      have hb':i.val<b.val:=(mem_filter.mp hb).2
      apply Fin.ext
      dsimp [e] at hab
      omega
    have hb:∀ j∈J,e j<n:=by intro j hj; dsimp [e]; omega
    have H:=injective_geom_shift J e hr h1 he hb
    have Hsum:∑ j:Fin n,insideTerm r m i j = ∑ j∈J,r^(e j+1) := by
      unfold J pre
      rw [filter_filter,sum_filter]
      apply sum_congr rfl
      intro j hj
      by_cases hj':j.val<m ∧ i.val<j.val
      · have E:j.val-i.val=e j+1:=by dsimp [e]; omega
        simp [insideTerm,hi,hj',E]
      · change ¬(j.val<m ∧ i<j) at hj'
        simp [insideTerm,hi,hj']
    rw [Hsum,if_pos hi]
    exact H
  · simp [insideTerm,hi]

lemma total_inside {n m:ℕ} {r:ℝ} (hr:0≤r) (h1:r<1):
    ∑ i:Fin n,∑ j:Fin n,insideTerm r m i j ≤ (m:ℝ)*r/(1-r) := by
  calc
    _ ≤ ∑ i:Fin n,if i.val<m then r/(1-r) else 0 := sum_le_sum fun i _=>inside_row hr h1 i
    _ = (pre n m).card*(r/(1-r)) := by
      rw [←sum_filter]
      simp [pre]
    _ ≤ (m:ℝ)*(r/(1-r)) := mul_le_mul_of_nonneg_right (by exact_mod_cast pre_card_le n m) (div_nonneg hr (sub_nonneg.mpr h1.le))
    _ = _ := by ring

lemma cross_row_eq {n m:ℕ} (r:ℝ) (i:Fin n):
    ∑ j:Fin n,crossTerm r m i j =
      (if i.val<m then r^(m-1-i.val) else 0)*(∑ j∈suf n m,r^(j.val-m+1)) := by
  by_cases hi:i.val<m
  · rw [if_pos hi,mul_sum]
    unfold suf
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases hj':m≤j.val
    · have E:j.val-i.val=(m-1-i.val)+(j.val-m+1):=by omega
      simp [crossTerm,hi,hj',E,pow_add]
    · simp [crossTerm,hi,hj']
  · simp [crossTerm,hi]

lemma cross_pre_bound (n m:ℕ) {r:ℝ} (hr:0≤r) (h1:r<1):
    ∑ i∈pre n m,r^(m-1-i.val) ≤ 1/(1-r) := by
  apply injective_geom (pre n m) (fun i=>m-1-i.val) hr h1 (N:=m)
  · intro a ha b hb h
    have ha':a.val<m:=mem_pre.mp ha
    have hb':b.val<m:=mem_pre.mp hb
    apply Fin.ext
    dsimp at h
    omega
  · intro i hi
    have H:i.val<m:=mem_pre.mp hi
    omega
lemma cross_suf_bound (n m:ℕ) {r:ℝ} (hr:0≤r) (h1:r<1):
    ∑ j∈suf n m,r^(j.val-m+1) ≤ r/(1-r) := by
  apply injective_geom_shift (suf n m) (fun i=>i.val-m) hr h1 (N:=n)
  · intro a ha b hb h
    have ha':m≤a.val:=mem_suf.mp ha
    have hb':m≤b.val:=mem_suf.mp hb
    apply Fin.ext
    dsimp at h
    omega
  · intro i hi
    omega
lemma total_cross {n m:ℕ} {r:ℝ} (hr:0≤r) (h1:r<1):
    ∑ i:Fin n,∑ j:Fin n,crossTerm r m i j ≤ r/(1-r)^2 := by
  simp_rw [cross_row_eq]
  rw [←sum_mul,←sum_filter]
  change (∑ i∈pre n m,r^(m-1-i.val))*(∑ j∈suf n m,r^(j.val-m+1))≤_
  calc
    _ ≤ (1/(1-r))*(r/(1-r)) :=
      mul_le_mul (cross_pre_bound n m hr h1) (cross_suf_bound n m hr h1)
        (sum_nonneg fun j _=>pow_nonneg hr _) (div_nonneg zero_le_one (sub_nonneg.mpr h1.le))
    _ = _ := by field_simp [ne_of_gt (sub_pos.mpr h1)]

#print axioms pre_card_le
#print axioms inside_row
#print axioms total_inside
#print axioms total_cross
end
end Footrule
