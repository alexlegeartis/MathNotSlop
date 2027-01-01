import Process
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

def pairTerm {m : ℕ} (G : IDLaw (Fin (m+1))) (r : ℤ) (h : ℕ) : ℂ :=
  let a := localTest m (Finsupp.single (0:ℤ) 1) r
  let b := localTest m (Finsupp.single (h:ℤ) 1) r
  G.psi (a-b)-G.psi a-G.psi (-b)

def window0 (m : ℕ) : Finset ℤ :=
  Finset.univ.image fun k : Fin (m+1) => -(k.val:ℤ)

def bothWindow (m h : ℕ) : Finset ℤ :=
  window0 m ∪ Finset.univ.image (fun k : Fin (m+1) => (h:ℤ)-(k.val:ℤ))

theorem window0_mem {m : ℕ} {r : ℤ} :
    r∈window0 m ↔ ∃ k : Fin (m+1), r+(k.val:ℤ)=0 := by
  simp only [window0,Finset.mem_image,Finset.mem_univ,true_and]
  constructor <;> rintro ⟨k,hk⟩ <;> exact ⟨k,by omega⟩

theorem single_support0 {j i : ℤ} {a : ℝ} (h : i ∈ (Finsupp.single j a).support) : i=j := by
  by_contra hn
  have H := Finsupp.mem_support_iff.mp h
  exact H (Finsupp.single_eq_of_ne hn)

theorem bothWindow_left {m h : ℕ} {i : ℤ} (hi : i ∈ (Finsupp.single (0:ℤ) (1:ℝ)).support)
    (k : Fin (m+1)) : i-(k.val:ℤ)∈bothWindow m h := by
  have e := single_support0 hi
  subst i
  exact Finset.mem_union_left _ (window0_mem.mpr ⟨k, by omega⟩)

theorem bothWindow_right {m h : ℕ} {i : ℤ} (hi : i ∈ (Finsupp.single (h:ℤ) (1:ℝ)).support)
    (k : Fin (m+1)) : i-(k.val:ℤ)∈bothWindow m h := by
  have e := single_support0 hi
  subst i
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)

theorem sum_pairTerm {m : ℕ} {P : IDLaw ℤ} {G : IDLaw (Fin (m+1))}
    (H : MAExp m P G) (h : ℕ) : cod P 0 (h:ℤ) = ∑ r ∈ window0 m, pairTerm G r h := by
  let A : ℤ →₀ ℝ := Finsupp.single 0 1
  let B : ℤ →₀ ℝ := Finsupp.single (h:ℤ) 1
  have hA : ∀ i∈A.support,∀ k : Fin (m+1), i-(k.val:ℤ)∈bothWindow m h := by
    intro i hi k; exact bothWindow_left hi k
  have hB : ∀ i∈B.support,∀ k : Fin (m+1), i-(k.val:ℤ)∈bothWindow m h := by
    intro i hi k; exact bothWindow_right hi k
  have hAB : ∀ i∈(A-B).support,∀ k : Fin (m+1), i-(k.val:ℤ)∈bothWindow m h := by
    intro i hi k
    have H' := Finsupp.support_sub hi
    rcases Finset.mem_union.mp H' with ha|hb
    · exact hA i ha k
    · exact hB i hb k
  have hNB : ∀ i∈(-B).support,∀ k : Fin (m+1), i-(k.val:ℤ)∈bothWindow m h := by
    simpa only [Finsupp.support_neg] using hB
  change P.psi (A-B)-P.psi A-P.psi (-B)=_
  rw [H _ _ hAB,H _ _ hA,H _ _ hNB,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  simp only [localTest_sub,localTest_neg]
  change ∑ r ∈ bothWindow m h, pairTerm G r h = _
  symm
  apply Finset.sum_subset (Finset.subset_union_left)
  intro r hr hr0
  have hz : localTest m A r=0 := by
    apply localTest_single_none
    intro k hk
    exact hr0 (window0_mem.mpr ⟨k,hk⟩)
  simp [pairTerm, ←show A = Finsupp.single (0:ℤ) 1 from rfl, hz, G.psi_zero]

theorem pairTerm_at {m : ℕ} (G : IDLaw (Fin (m+1))) (k : Fin (m+1)) (h : ℕ) :
    pairTerm G (-(k.val:ℤ)) h =
      if hh : k.val+h<m+1 then cod G k ⟨k.val+h,hh⟩ else 0 := by
  unfold pairTerm
  rw [localTest_single_some m 0 (-(k.val:ℤ)) k (by omega)]
  by_cases hh : k.val+h<m+1
  · rw [dif_pos hh]
    rw [localTest_single_some m (h:ℤ) (-(k.val:ℤ)) ⟨k.val+h,hh⟩ (by simp)]
    rfl
  · rw [dif_neg hh]
    have hz : localTest m (Finsupp.single (h:ℤ) 1) (-(k.val:ℤ))=0 := by
      apply localTest_single_none
      intro j hj
      have := j.isLt
      omega
    simp [hz,G.psi_zero]

theorem ma_lag {m : ℕ} {P : IDLaw ℤ} {G : IDLaw (Fin (m+1))}
    (H : MAExp m P G) (h : ℕ) :
    cod P 0 (h:ℤ) = ∑ k : Fin (m+1),
      if hh : k.val+h<m+1 then cod G k ⟨k.val+h,hh⟩ else 0 := by
  rw [sum_pairTerm H]
  unfold window0
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun k _ => pairTerm_at G k h
  · intro a ha b hb he
    change -(a.val:ℤ)=-(b.val:ℤ) at he
    apply Fin.ext
    omega

end
end Codiff
