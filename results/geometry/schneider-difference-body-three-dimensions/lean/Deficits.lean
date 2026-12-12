import Extremum
import Mathlib.Data.Finset.Powerset

open scoped BigOperators
namespace SchneiderThree
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def oneThree (i : ι) (j : ι) : ℕ := if j = i then 3 else 0
def twoOne (i k : ι) (j : ι) : ℕ := if j = i then 2 else if j = k then 1 else 0
def allOne (s : Finset ι) (j : ι) : ℕ := if j ∈ s then 1 else 0

theorem deficits_cases (d : ι → ℕ) (h : ∑ j, d j = 3) :
    (∃ i, d = oneThree i) ∨ (∃ i k, i ≠ k ∧ d = twoOne i k) ∨
      (∃ s : Finset ι, s.card = 3 ∧ d = allOne s) := by
  let s := Finset.univ.filter fun i => d i ≠ 0
  have smem (i : ι) : i ∈ s ↔ d i ≠ 0 := by simp [s]
  have hs : ∑ i ∈ s, d i = 3 := by
    rw [show s = _ from rfl, Finset.sum_filter, ← h]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  have hcard : s.card ≤ 3 := by
    rw [← hs, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi => by have := (smem i).mp hi; omega
  have hn : s.card ≠ 0 := by
    intro hz
    rw [Finset.card_eq_zero.mp hz] at hs
    simp at hs
  have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hv : d i = 3 := by simpa [hi] using hs
    left
    refine ⟨i, funext fun j => ?_⟩
    by_cases H : j = i
    · simp [oneThree, H, hv]
    · have hnot : j ∉ s := by simp [hi,H]
      have hzero : d j = 0 := by simpa [smem j] using hnot
      simp [oneThree,H,hzero]
  · obtain ⟨i,k,hik,hikS⟩ := Finset.card_eq_two.mp h2
    have hh : d i + d k = 3 := by simpa [hikS, hik] using hs
    have hdi := (smem i).mp (by simp [hikS])
    have hdk := (smem k).mp (by simp [hikS])
    have mk (a b : ι) (hab : a ≠ b) (hS : s = {a,b}) (ha : d a = 2)
        (hb : d b = 1) : d = twoOne a b := by
      funext j
      by_cases hj : j = a
      · simp [twoOne,hj,ha]
      by_cases hk : j = b
      · simp [twoOne,hk,hb,hab.symm]
      have hz : d j = 0 := by
        have hnot : j ∉ s := by simp [hS,hj,hk]
        simpa [smem j] using hnot
      simp [twoOne,hj,hk,hz]
    right; left
    by_cases Hd : d i = 2
    · exact ⟨i,k,hik,mk i k hik hikS Hd (by omega)⟩
    · refine ⟨k,i,hik.symm,mk k i hik.symm ?_ (by omega) (by omega)⟩
      rw [hikS]
      ext j
      simp [or_comm]
  · right; right
    refine ⟨s,h3,funext fun j => ?_⟩
    by_cases hj : j ∈ s
    · have hsum : ∑ i ∈ s.erase j, d i ≥ 2 := by
        have hcc : (s.erase j).card = 2 := by rw [Finset.card_erase_of_mem hj, h3]
        rw [← hcc, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun i hi => by
          have := (smem i).mp (Finset.mem_of_mem_erase hi)
          omega
      have hh := Finset.sum_erase_add s d hj
      rw [hs] at hh
      have hp := (smem j).mp hj
      have hd : d j = 1 := by omega
      simp [allOne,hj,hd]
    · have hz : d j = 0 := by simpa [smem j] using hj
      simp [allOne,hj,hz]

#print axioms deficits_cases
end SchneiderThree
