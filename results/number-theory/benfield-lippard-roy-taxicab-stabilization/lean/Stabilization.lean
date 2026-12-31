import Uniform
namespace Taxicab

def A (k m : ℕ) : Set ℕ := {E | P k E = m}

def exactValues (k j m : ℕ) : Set ℕ :=
  {L | 0<L ∧ (reprs k j L).ncard = m}

noncomputable def minimum (k j m : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ L, L ∈ exactValues k j m then some (Nat.find h) else none

theorem finite_A_of_uniform {k m j0 B : ℕ} (hk : 0 < k)
    (base : ∀ E, B ≤ E → (limited k j0 E).Nonempty) : (A k m).Finite := by
  apply (Set.finite_Iio (B+E0 k m)).subset
  intro E hE
  change P k E = m at hE
  change E < B+E0 k m
  by_contra! h
  have hh := many_unlimited k m j0 B hk base h
  omega

def threshold (k m j0 B : ℕ) : ℕ :=
  max (H k m+j0) (max ((B+E0 k m-1)/weight k 2) 1)

theorem exact_threshold {k m j0 B : ℕ} (hk : 0 < k) (hm : 0 < m)
    (base : ∀ E, B ≤ E → (limited k j0 E).Nonempty)
    {j : ℕ} (hj : threshold k m j0 B ≤ j) :
    exactValues k j m = (fun E => j+E) '' A k m := by
  have hlarge : H k m+j0 ≤ j := le_trans (le_max_left _ _) hj
  have hj1 : 1 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
  have hdiv : (B+E0 k m-1)/weight k 2 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
  have stable : ∀ E, E < B+E0 k m → Pj k j E = P k E := by
    intro E hE
    apply count_eq hk
    exact (Nat.div_le_div_right (by omega)).trans hdiv
  ext L
  constructor
  · intro hL
    have hc : (reprs k j L).ncard = m := hL.2
    have hne : (reprs k j L).Nonempty := by
      by_contra hn
      have he := Set.not_nonempty_iff_eq_empty.mp hn
      rw [he, Set.ncard_empty] at hc
      omega
    obtain ⟨s, hs⟩ := hne
    have hle := repr_lower k j L hs
    let E := L-j
    have hsum : L = j+E := by dsimp [E]; omega
    have hcount : Pj k j E = m := by rwa [hsum, repr_count] at hc
    have hsmall : E < B+E0 k m := by
      by_contra! hbig
      have hh := many k m j0 B hk base hlarge hbig
      omega
    exact ⟨E, (stable E hsmall).symm.trans hcount, hsum.symm⟩
  · rintro ⟨E, hE, rfl⟩
    change P k E = m at hE
    have hsmall : E < B+E0 k m := by
      by_contra! hbig
      have hh := many_unlimited k m j0 B hk base hbig
      omega
    refine ⟨by change 0 < j+E; omega, ?_⟩
    rw [repr_count, stable E hsmall, hE]

theorem stabilization (waring : PositiveWaring) (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (A k m).Finite ∧ ∃ J : ℕ, 1 ≤ J ∧ ∀ j, J ≤ j →
      exactValues k j m = (fun E => j+E) '' A k m := by
  obtain ⟨j0, B, hj0, hB, hbase⟩ := waring_excess waring k hk
  have hk' : 0 < k := by omega
  have hm' : 0 < m := by omega
  refine ⟨finite_A_of_uniform hk' hbase, threshold k m j0 B, ?_, ?_⟩
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · intro j hj
    exact exact_threshold hk' hm' hbase hj

theorem minimum_none_of_empty {k j m : ℕ} (h : exactValues k j m = ∅) :
    minimum k j m = none := by
  classical
  unfold minimum
  rw [dif_neg]
  simp [h]

theorem minimum_some_of_least {k j m L : ℕ} (hL : L ∈ exactValues k j m)
    (hle : ∀ t ∈ exactValues k j m, L ≤ t) : minimum k j m = some L := by
  classical
  unfold minimum
  have hn : ∃ t, t ∈ exactValues k j m := ⟨L,hL⟩
  rw [dif_pos hn]
  congr 1
  exact le_antisymm (Nat.find_min' hn hL) (hle _ (Nat.find_spec hn))

theorem eventual_minimum (waring : PositiveWaring) (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ∃ J : ℕ, 1 ≤ J ∧
      ((A k m = ∅ ∧ ∀ j, J ≤ j → minimum k j m = none) ∨
       (∃ e ∈ A k m, (∀ E ∈ A k m, e ≤ E) ∧
         ∀ j, J ≤ j → minimum k j m = some (j+e))) := by
  classical
  obtain ⟨hfin,J,hJ,heq⟩ := stabilization waring k m hk hm
  refine ⟨J,hJ,?_⟩
  by_cases hn : (A k m).Nonempty
  · obtain ⟨E,hE⟩ := hn
    have hex : ∃ e, e ∈ A k m := ⟨E,hE⟩
    let e := Nat.find hex
    have he : e ∈ A k m := Nat.find_spec hex
    have hleast : ∀ t ∈ A k m, e ≤ t := fun t ht => Nat.find_min' hex ht
    right
    refine ⟨e,he,hleast,?_⟩
    intro j hj
    apply minimum_some_of_least
    · rw [heq j hj]
      exact ⟨e,he,rfl⟩
    · intro t ht
      rw [heq j hj] at ht
      obtain ⟨z,hz,rfl⟩ := ht
      exact Nat.add_le_add_left (hleast z hz) _
  · left
    have hempty := Set.not_nonempty_iff_eq_empty.mp hn
    refine ⟨hempty,?_⟩
    intro j hj
    apply minimum_none_of_empty
    rw [heq j hj, hempty, Set.image_empty]

theorem conjecture_1_6 (waring : PositiveWaring) :
    ∀ k m : ℕ, 2 ≤ k → 2 ≤ m → ∃ J : ℕ, 1 ≤ J ∧
      ((∀ j ≥ J, ∃ L : ℕ, minimum k j m = some L ∧ minimum k (j+1) m = some (L+1)) ∨
        (∀ j ≥ J, minimum k j m = none)) := by
  intro k m hk hm
  obtain ⟨J,hJ,h⟩ := eventual_minimum waring k m hk hm
  refine ⟨J,hJ,?_⟩
  rcases h with ⟨_,he⟩ | ⟨e,_,_,he⟩
  · exact Or.inr he
  · left
    intro j hj
    refine ⟨j+e,he j hj,?_⟩
    rw [he (j+1) (by omega), show j+1+e = j+e+1 by omega]

end Taxicab
