import Basics
import Families
import Mathlib.Tactic.FinCases
namespace Blockwise
open Finset
def support {n : ℕ} (s : Shape n) : Finset (Fin s.k) :=
  univ.filter (fun i=>1<s.len i)
@[simp] lemma mem_support {n : ℕ} (s : Shape n) (i : Fin s.k) : i∈support s ↔ 1<s.len i := by
  simp [support]
lemma length_of_nonmem {n : ℕ} (s : Shape n) {i : Fin s.k} (h : i∉support s) : s.len i=1 := by
  have H := s.pos i
  simp only [mem_support,not_lt] at h; omega
lemma excess_total {n : ℕ} (s : Shape n) : s.k+(∑ i,(s.len i-1))=n := by
  calc
    _ = ∑ i : Fin s.k, (1+(s.len i-1)) := by rw [sum_add_distrib]; simp
    _ = ∑ i,s.len i := by
      apply Finset.sum_congr rfl
      intro i _
      have := s.pos i
      omega
    _ = n := s.total
lemma excess_pair {n : ℕ} (s : Shape n) {i j : Fin s.k} (h : i≠j) :
    (s.len i-1)+(s.len j-1)≤n-s.k := by
  classical
  have H := Finset.sum_le_sum_of_subset_of_nonneg
      (s:={i,j}) (t:=univ) (f:=fun i=>s.len i-1) (subset_univ _)
      (fun _ _ _=>Nat.zero_le _)
  rw [sum_insert (by simpa using h),sum_singleton] at H
  have E := excess_total s
  omega
lemma giant_support {n : ℕ} (s : Shape n) {i : Fin s.k}
    (h : n-4≤s.len i) (hn : 20≤n) : support s={i} := by
  ext j
  by_cases e:j=i
  · subst j
    simp [mem_support]; omega
  · simp only [mem_singleton,e,iff_false]
    intro hj
    have H := excess_pair s e
    have K := s.hk
    have J := (mem_support s j).mp hj
    rcases s.allowed j with q|q <;> omega
lemma shape_uniform {n : ℕ} (s : Shape n) {j : ℕ} (hj:4≤j)
    (h : ∀ i∈support s,s.len i=j) :
    (∀ i,s.len i=if i∈support s then j else 1) ∧ s.k+(support s).card*(j-1)=n := by
  have E (i : Fin s.k) : s.len i=if i∈support s then j else 1 := by
    split
    · exact h i ‹_›
    · exact length_of_nonmem s ‹_›
  refine ⟨E,?_⟩
  have Q (i : Fin s.k) : s.len i-1=if i∈support s then j-1 else 0 := by
    by_cases hi:i∈support s
    · rw [if_pos hi,h i hi]
    · rw [if_neg hi,length_of_nonmem s hi]
  have H := excess_total s
  simp_rw [Q] at H
  rw [sum_ite_mem_eq (support s) (fun _=>j-1),sum_const] at H
  simpa using H

/-- All six configurations, expressed by arity, common large size,
    and the exact number of large children. -/
def shapeCode (n : ℕ) (u : Fin 6) : ℕ × ℕ × ℕ :=
  match u.val with
  | 0 => (n-3,1,4)
  | 1 => (n-4,1,5)
  | 2 => (n-5,1,6)
  | 3 => (n-6,2,4)
  | 4 => (4,1,n-3)
  | _ => (5,1,n-4)
def arity (n : ℕ) (u : Fin 6) := (shapeCode n u).1
def multiplicity (n : ℕ) (u : Fin 6) := (shapeCode n u).2.1
def large (n : ℕ) (u : Fin 6) := (shapeCode n u).2.2
lemma code_k {n : ℕ} (hn : 20≤n) (u : Fin 6) : 4≤arity n u := by
  fin_cases u <;> simp [arity,shapeCode] <;> omega
lemma code_l {n : ℕ} (hn : 20≤n) (u : Fin 6) : 4≤large n u := by
  fin_cases u <;> simp [large,shapeCode] <;> omega
lemma code_sum {n : ℕ} (hn : 20≤n) (u : Fin 6) :
    arity n u + multiplicity n u*(large n u-1)=n := by
  fin_cases u <;> simp [arity,multiplicity,large,shapeCode] <;> omega
lemma code_d {n : ℕ} (u : Fin 6) : 0<multiplicity n u := by
  fin_cases u <;> simp [multiplicity,shapeCode]
def Kind {n : ℕ} (s : Shape n) (u : Fin 6) : Prop :=
  s.k=arity n u ∧ (support s).card=multiplicity n u ∧ ∀ i∈support s,s.len i=large n u
lemma kind_unique {n : ℕ} (hn : 20≤n) (s : Shape n) {u v : Fin 6}
    (hu : Kind s u) (hv : Kind s v) : u=v := by
  have h := hu.1.symm.trans hv.1
  -- For n>=20 all six arities are distinct.
  fin_cases u <;> fin_cases v <;> simp [arity,shapeCode] at h ⊢ <;> omega

lemma uniform_kind {n : ℕ} (hn : 20≤n) (s : Shape n) (u : Fin 6)
    (hc : (support s).card=multiplicity n u)
    (h : ∀ i∈support s,s.len i=large n u) : Kind s u := by
  obtain ⟨_,H⟩ := shape_uniform s (code_l hn u) h
  have T := code_sum hn u
  rw [hc] at H
  exact ⟨by omega,hc,h⟩

/-- Shape-level exhaustive residual alternatives, before any probabilities. -/
theorem classify {n : ℕ} (hn : 20≤n) (s : Shape n) (hex : ∃ i,1<s.len i) :
    (∃ u : Fin 6, Kind s u) ∨
    (∃ i, 7≤s.len i ∧ s.len i≤n-5) ∨
    (∃ i j : Fin s.k, i≠j ∧ 4≤s.len i ∧ s.len i≤6 ∧ 4≤s.len j ∧ s.len j≤6 ∧ 9≤s.len i+s.len j) ∨
    (∃ i j l : Fin s.k, i≠j ∧ i≠l ∧ j≠l ∧ s.len i=4 ∧ s.len j=4 ∧ s.len l=4) := by
  classical
  by_cases hm : ∃ i,7≤s.len i ∧ s.len i≤n-5
  · exact Or.inr (Or.inl hm)
  by_cases hg : ∃ i,n-4≤s.len i
  · obtain ⟨i,hi⟩ := hg
    have hs := giant_support s hi hn
    have F := s.length_bound i
    have U (j) (hj : j∈support s) : s.len j=s.len i := by
      rw [hs,mem_singleton] at hj
      rw [hj]
    left
    by_cases h : s.len i=n-3
    · refine ⟨4,uniform_kind hn s 4 ?_ ?_⟩
      · simp [hs,multiplicity,shapeCode]
      · intro j hj; simpa [large,shapeCode,h] using U j hj
    · have h' : s.len i=n-4 := by omega
      refine ⟨5,uniform_kind hn s 5 ?_ ?_⟩
      · simp [hs,multiplicity,shapeCode]
      · intro j hj; simpa [large,shapeCode,h'] using U j hj
  have small (i : Fin s.k) (hi : i∈support s) : 4≤s.len i ∧ s.len i≤6 := by
    have H := (mem_support s i).mp hi
    have g : ¬ n-4≤s.len i := fun h=>hg ⟨i,h⟩
    have m : ¬(7≤s.len i ∧ s.len i≤n-5) := fun h=>hm ⟨i,h⟩
    rcases s.allowed i with h|h <;> omega
  obtain ⟨i,hi⟩ := hex
  have him : i∈support s := (mem_support s i).mpr hi
  by_cases h1 : (support s).card=1
  · have eq : support s={i} := by
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h1
      rw [hj,mem_singleton] at him
      simpa [him] using hj
    have U (j) (hj : j∈support s) : s.len j=s.len i := by rw [eq,mem_singleton] at hj; rw [hj]
    left
    have L := small i him
    by_cases h : s.len i=4
    · exact ⟨0,uniform_kind hn s 0 (by simpa [multiplicity,shapeCode] using h1)
        (fun j hj=>by simpa [large,shapeCode,h] using U j hj)⟩
    by_cases h' : s.len i=5
    · exact ⟨1,uniform_kind hn s 1 (by simpa [multiplicity,shapeCode] using h1)
        (fun j hj=>by simpa [large,shapeCode,h'] using U j hj)⟩
    have h'' : s.len i=6 := by omega
    exact ⟨2,uniform_kind hn s 2 (by simpa [multiplicity,shapeCode] using h1)
      (fun j hj=>by simpa [large,shapeCode,h''] using U j hj)⟩
  have hc : 2≤(support s).card := by
    have := Finset.card_pos.mpr ⟨i,him⟩; omega
  by_cases h5 : ∃ j∈support s,5≤s.len j
  · obtain ⟨j,hj,h5⟩ := h5
    have H : ((support s).erase j).Nonempty := by
      rw [←Finset.card_pos,Finset.card_erase_of_mem hj]; omega
    obtain ⟨l,hl⟩ := H
    obtain ⟨hne,hl⟩ := mem_erase.mp hl
    have J := small j hj
    have L := small l hl
    exact Or.inr (Or.inr (Or.inl ⟨j,l,hne.symm,J.1,J.2,L.1,L.2,by omega⟩))
  have all4 (j : Fin s.k) (hj : j∈support s) : s.len j=4 := by
    have H := small j hj
    have H' : ¬5≤s.len j := fun h=>h5 ⟨j,hj,h⟩
    omega
  by_cases h2 : (support s).card=2
  · exact Or.inl ⟨3,uniform_kind hn s 3 (by simpa [multiplicity,shapeCode] using h2)
      (fun j hj=>by simpa [large,shapeCode] using all4 j hj)⟩
  have H : ((support s).erase i).Nonempty := by
    rw [←Finset.card_pos,Finset.card_erase_of_mem him]; omega
  obtain ⟨j,hj⟩ := H
  obtain ⟨hne,hjm⟩ := mem_erase.mp hj
  have H' : (((support s).erase i).erase j).Nonempty := by
    rw [←Finset.card_pos,Finset.card_erase_of_mem hj,Finset.card_erase_of_mem him]; omega
  obtain ⟨l,hl⟩ := H'
  obtain ⟨hnl,hl⟩ := mem_erase.mp hl
  obtain ⟨hnl',hlm⟩ := mem_erase.mp hl
  exact Or.inr (Or.inr (Or.inr ⟨i,j,l,hne.symm,hnl'.symm,hnl.symm,all4 i him,all4 j hjm,all4 l hlm⟩))
end Blockwise
