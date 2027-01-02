import Balance
import FourCore
import Select
import CoreCount

open List Finset
open scoped BigOperators
namespace Johnson

theorem ternary_extension (T : TernaryExistence) {k q r s : ℕ}
    (hk : 3≤k) (hq : 1≤q) (hs : s≤3) (hsr : s≤r) (hrem : r-s≤k-3)
    (hgap : q+1≤3*q+s) (ha : allowedCore (3*q+s)) :
    ∃ w : List (Fin k),w.length=k*q+r ∧ Level w ∧ CSF w := by
  obtain ⟨v,hvlen,hvlevel,hvSF⟩ := T (3*q+s) (by omega) ha
  have hnonempty : v≠[] := by
    intro h; rw [h] at hvlen; simp at hvlen; omega
  have hsum : ∑ a : Fin 3,v.count a=3*q+s := (total_count v).trans hvlen
  have hbound : ∀ a : Fin 3,q≤v.count a ∧ v.count a≤q+1 :=
    ternary_bounds (fun a=>v.count a) q s hs hsum hvlevel
  have e := extend_level (t:=3) (d:=k-3) (q:=q) (h:=r-s) v hvSF hnonempty hbound hrem (by rw [hvlen]; exact hgap)
  rw [Nat.add_sub_of_le hk] at e
  obtain ⟨w,hlen,hlev,hsf⟩ := e
  refine ⟨w,?_ ,hlev,hsf⟩
  have hm : (k-3)*q+3*q=k*q := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hk]
  rw [hvlen] at hlen
  omega

theorem four_extension {k r : ℕ} (hk : 4≤k) (hr : r≤k-4) :
    ∃ w : List (Fin k),w.length=k*3+r ∧ Level w ∧ CSF w := by
  have hbound (a : Fin 4) : 3≤fourCore.count a ∧ fourCore.count a≤3+1 := by
    rw [four_count a]; decide
  have hnonempty : fourCore≠[] := by decide
  have e := extend_level (t:=4) (d:=k-4) (q:=3) (h:=r) fourCore four_csf hnonempty hbound hr (by rw [four_length]; decide)
  rw [Nat.add_sub_of_le hk] at e
  obtain ⟨w,hlen,hlev,hsf⟩ := e
  refine ⟨w,?_ ,hlev,hsf⟩
  rw [four_length] at hlen
  omega

-- Includes n=18, as well as the literal conjecture's n>18.
theorem all_alphabets (T : TernaryExistence) (k n : ℕ) (hk : 3≤k) (hn : 18≤n) :
    ∃ w : List (Fin k),w.length=n ∧ Level w ∧ CSF w := by
  by_cases hk3 : k=3
  · subst k
    exact T n (by omega) (by unfold allowedCore; repeat' constructor <;> omega)
  have hk4 : 4≤k := by omega
  let q := n/k
  let r := n%k
  have hr : r<k := Nat.mod_lt _ (by omega)
  have hnr : k*q+r=n := by
    dsimp [q,r]
    simpa [Nat.add_comm] using Nat.mod_add_div n k
  by_cases hq0 : q=0
  · have e := distinct_word k n (by rw [hq0, Nat.mul_zero,zero_add] at hnr; omega)
    exact e
  have hq : 1≤q := Nat.one_le_iff_ne_zero.mpr hq0
  have hn' : 18≤k*q+r := by rwa [hnr]
  rcases selectCore hk4 hq hr hn' with ⟨hq3,hrr⟩|⟨s,hs,hsr,hrem,hgap,ha⟩
  · have H := four_extension hk4 hrr
    rw [←hq3,hnr] at H
    exact H
  · have H := ternary_extension T hk hq hs hsr hrem hgap ha
    rw [hnr] at H
    exact H

theorem johnson_conjecture (T : TernaryExistence) (k n : ℕ) (hk : 3≤k) (hn : 18<n) :
    ∃ w : List (Fin k),w.length=n ∧ Level w ∧ CSF w :=
  all_alphabets T k n hk (by omega)

end Johnson
