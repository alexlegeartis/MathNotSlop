import Projection

open Finset BigOperators
namespace Layered

variable {s : ℕ} (n : Fin s → ℕ) (hn : ∀ j, 0 < n j)

noncomputable def boundaries (S : Finset (Fin s)) : Finset (Option (Fin s)) :=
  open Classical in insert none (S.image some)

theorem mem_boundaries (S : Finset (Fin s)) (d : Option (Fin s)) :
    d ∈ boundaries S ↔ d.elim True (fun k => k ∈ S) := by
  classical
  cases d <;> simp [boundaries]

theorem boundary_injective : Function.Injective (boundary n hn) := by
  intro d e h
  cases d <;> cases e <;> simp [boundary] at h ⊢
  exact h.1

theorem boundary_canonical (S : Finset (Fin s)) (d : Option (Fin s))
    (hd : d ∈ boundaries S) : canonical n S (boundary n hn d) := by
  rw [mem_boundaries] at hd
  cases d <;> exact hd

theorem card_boundary (S : Finset (Fin s)) (d : Option (Fin s)) (hd : d ∈ boundaries S) :
    (fiber n (whole n S) (boundary n hn d)).card = gapCount n (gap S d) := by
  rw [mem_boundaries] at hd
  cases d with
  | none => exact card_boundary_none n hn S
  | some k => exact card_boundary_some n hn S k hd

theorem fiber_eq_of_mem (Q : Finset (Coord n)) (c d : Code n) (h : d ∈ fiber n Q c) :
    fiber n Q d = fiber n Q c := by
  rw [mem_fiber] at h
  ext e
  simp only [mem_fiber]
  exact ⟨agrees_trans n h, agrees_trans n (agrees_symm n h)⟩

theorem canonical_fibers_disjoint (S : Finset (Fin s)) :
    (canonicalCodes n S : Set (Code n)).PairwiseDisjoint (fiber n (whole n S)) := by
  classical
  intro c hc d hd hne
  change Disjoint (fiber n (whole n S) c) (fiber n (whole n S) d)
  rw [Finset.disjoint_left]
  intro e hec hed
  apply hne
  exact canonical_agrees_inj n S c d
    ((mem_canonicalCodes n S c).mp hc) ((mem_canonicalCodes n S d).mp hd)
    (agrees_trans n ((mem_fiber n _ _ _).mp hec)
      (agrees_symm n ((mem_fiber n _ _ _).mp hed)))

theorem canonical_fibers_cover (S : Finset (Fin s)) :
    (canonicalCodes n S).biUnion (fiber n (whole n S)) = univ := by
  classical
  ext c
  simp only [mem_biUnion,mem_univ,iff_true,mem_canonicalCodes,mem_fiber]
  exact ⟨retract n S c,retract_canonical n S c,agrees_symm n (retract_agrees n S c)⟩

include hn in
theorem log_fiber_sum (S : Finset (Fin s)) :
    (∑ c : Code n, Real.log ((fiber n (whole n S) c).card)) =
      ∑ d ∈ boundaries S, (gapCount n (gap S d) : ℝ) * Real.log (gapCount n (gap S d)) := by
  classical
  rw [← canonical_fibers_cover n S, sum_biUnion (canonical_fibers_disjoint n S)]
  have he (c : Code n) :
      ∑ x ∈ fiber n (whole n S) c, Real.log ((fiber n (whole n S) x).card) =
      (fiber n (whole n S) c).card * Real.log ((fiber n (whole n S) c).card) := by
    calc
      _ = ∑ _x ∈ fiber n (whole n S) c, Real.log ((fiber n (whole n S) c).card) := by
        apply sum_congr rfl
        intro x hx
        rw [fiber_eq_of_mem n _ c x hx]
      _ = _ := by simp
  simp_rw [he]
  let B := (boundaries S).image (boundary n hn)
  have hsub : B ⊆ canonicalCodes n S := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    exact (mem_canonicalCodes n S _).mpr (boundary_canonical n hn S d hd)
  rw [← sum_subset hsub]
  · rw [sum_image]
    · apply sum_congr rfl
      intro d hd
      rw [card_boundary n hn S d hd]
    · exact fun _ _ _ _ h => boundary_injective n hn h
  · intro c hc hnot
    have hc' := (mem_canonicalCodes n S c).mp hc
    cases c with
    | none =>
      exfalso
      apply hnot
      exact mem_image.mpr ⟨none,(mem_boundaries S none).mpr trivial,rfl⟩
    | some p =>
      rcases p with ⟨j,u⟩
      have hu : u.1 ≠ univ := by
        intro e
        apply hnot
        refine mem_image.mpr ⟨some j,(mem_boundaries S (some j)).mpr hc',?_⟩
        unfold boundary
        simp only [Option.some.injEq, Sigma.mk.injEq, true_and, heq_eq_eq]
        exact Subtype.ext e.symm
      rw [mixed_fiber n S j hc' u hu]
      simp

include hn in
theorem entropy_whole_uniform (S : Finset (Fin s)) :
    entropy n (uniform (Code n)) (whole n S) =
      Real.log (count n) -
      (∑ d ∈ boundaries S, (gapCount n (gap S d) : ℝ) * Real.log (gapCount n (gap S d))) / count n := by
  rw [entropy_uniform,log_fiber_sum n hn]

def Consecutive (I : Finset (Fin s)) : Prop :=
  ∀ i ∈ I, ∀ k ∈ I, ∀ j, i ≤ j → j ≤ k → j ∈ I

theorem gap_consecutive (S : Finset (Fin s)) (d : Option (Fin s)) :
    Consecutive (gap S d) := by
  intro i hi k hk j hij hjk
  rw [mem_gap] at hi hk ⊢
  refine ⟨lt_of_le_of_lt hjk hk.1,?_⟩
  intro l hl hld
  exact lt_of_lt_of_le (hi.2 l hl hld) hij

theorem gap_omitted (S : Finset (Fin s)) (d : Option (Fin s)) :
    gap S d ⊆ univ \ S := by
  intro i hi
  rw [mem_gap] at hi
  simp only [mem_sdiff,mem_univ,true_and]
  intro h
  exact (lt_irrefl i) (hi.2 i h hi.1)

theorem cut_injective : Function.Injective (@cut s) := by
  intro d e h
  cases d <;> cases e <;> simp [cut] at h ⊢
  · exact (Nat.ne_of_gt (Fin.isLt _)) h
  · exact (Nat.ne_of_lt (Fin.isLt _)) h
  · exact Fin.ext h

theorem gaps_disjoint (S : Finset (Fin s)) :
    (boundaries S : Set (Option (Fin s))).PairwiseDisjoint (gap S) := by
  classical
  intro d hd e he hne
  change Disjoint (gap S d) (gap S e)
  rw [Finset.disjoint_left]
  intro i hid hie
  rw [mem_gap] at hid hie
  change d ∈ boundaries S at hd
  change e ∈ boundaries S at he
  rw [mem_boundaries] at hd he
  rcases lt_trichotomy (cut d) (cut e) with h | h | h
  · cases d with
    | none =>
      cases e with
      | none => exact (lt_irrefl _ h)
      | some k => exact (not_lt_of_ge k.isLt.le h)
    | some k =>
      exact (not_lt_of_ge hid.1.le) (hie.2 k hd h)
  · exact hne (cut_injective h)
  · cases e with
    | none =>
      cases d with
      | none => exact (lt_irrefl _ h)
      | some k => exact (not_lt_of_ge k.isLt.le h)
    | some k =>
      exact (not_lt_of_ge hie.1.le) (hid.2 k he h)

theorem gaps_cover (S : Finset (Fin s)) : (boundaries S).biUnion (gap S) = univ \ S := by
  classical
  apply le_antisymm
  · intro i hi
    obtain ⟨d,hd,hi'⟩ := mem_biUnion.mp hi
    exact gap_omitted S d hi'
  · intro i hi
    have hiS := (mem_sdiff.mp hi).2
    let V := S.filter (fun j => i ≤ j)
    by_cases h : V.Nonempty
    · let k := V.min' h
      have hk := mem_filter.mp (V.min'_mem h)
      refine mem_biUnion.mpr ⟨some k,(mem_boundaries S _).mpr hk.1,(mem_gap S _ _).mpr ⟨?_,?_⟩⟩
      · exact lt_of_le_of_ne hk.2 (fun e => hiS ((Fin.ext e : i = k) ▸ hk.1))
      · intro j hj hjk
        by_contra hij
        have hjV : j ∈ V := mem_filter.mpr ⟨hj,le_of_not_gt hij⟩
        exact (not_le_of_gt hjk) (V.min'_le j hjV)
    · refine mem_biUnion.mpr ⟨none,(mem_boundaries S _).mpr trivial,(mem_gap S _ _).mpr ⟨i.isLt,?_⟩⟩
      intro j hj hjlt
      by_contra hij
      exact h ⟨j,mem_filter.mpr ⟨hj,le_of_not_gt hij⟩⟩

theorem sum_gap_sizes (S : Finset (Fin s)) :
    ∑ d ∈ boundaries S, ∑ j ∈ gap S d, n j = total n - ∑ j ∈ S, n j := by
  classical
  rw [← sum_biUnion (gaps_disjoint S),gaps_cover]
  unfold total
  have h := sum_sdiff (s₁ := S) (s₂ := (univ : Finset (Fin s))) (f := n) (subset_univ S)
  omega

theorem gap_of_complement (I : Finset (Fin s)) (hI : I.Nonempty) (hC : Consecutive I) :
    ∃ d ∈ boundaries (univ \ I), gap (univ \ I) d = I := by
  classical
  let S := (univ : Finset (Fin s)) \ I
  let i := I.max' hI
  have hiI : i ∈ I := I.max'_mem hI
  have hi : i ∈ (boundaries S).biUnion (gap S) := by
    rw [gaps_cover]; simp [S,hiI]
  obtain ⟨d,hd,hid⟩ := mem_biUnion.mp hi
  refine ⟨d,hd,le_antisymm ?_ ?_⟩
  · intro j hj
    have hm := gap_omitted S d hj
    simpa [S] using hm
  · intro j hj
    have hji := I.le_max' j hj
    rw [mem_gap] at hid ⊢
    refine ⟨lt_of_le_of_lt hji hid.1,?_⟩
    intro k hk hkd
    have hki : k < i := hid.2 k hk hkd
    by_contra hkj
    have hkI := hC j hj i hiI k (le_of_not_gt hkj) hki.le
    exact (mem_sdiff.mp hk).2 hkI

end Layered

