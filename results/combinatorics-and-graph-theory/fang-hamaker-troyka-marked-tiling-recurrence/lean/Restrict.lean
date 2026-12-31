import Steps

namespace FHT
open Finset
noncomputable section

/-- All unwanted complete orbits can be deleted, using only the first two
source moves, from any current active set. -/
theorem restrictReach_aux {n : ℕ} (m : ℕ) :
    ∀ (s : State n), s.active.card = m →
      ∀ (T : Finset (Fin n)) (ht : T ⊆ s.active)
      (hc : ∀ x ∈ T, s.perm.1 x ∈ T),
      Relation.ReflTransGen Step s (restrictActive s T hc) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s hm T ht hc
    by_cases h : s.active = T
    · have eq : restrictActive s T hc = s := by
        cases s
        cases h
        rfl
      rw [eq]
    · have hex : ∃ i ∈ s.active, i ∉ T := by
        by_contra hn
        apply h
        apply Finset.Subset.antisymm _ ht
        intro x hx
        by_contra hnx
        exact hn ⟨x,hx,hnx⟩
      obtain ⟨i,hi,hit⟩ := hex
      by_cases hfix : s.perm.1 i = i
      · let s' := deleteFixed s i hfix
        have hsub : T ⊆ s'.active := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun e => hit (e ▸ hx),ht hx⟩
        have hlt : s'.active.card < m := by
          rw [← hm]
          exact Finset.card_erase_lt_of_mem hi
        have hstep : Step s s' := Step.fixed s i hi hfix
        exact Relation.ReflTransGen.head hstep (ih _ hlt s' rfl T hsub hc)
      · let j := s.perm.1 i
        have hjt : j ∉ T := by
          intro hJ
          have h := hc j hJ
          change s.perm.1 (s.perm.1 i) ∈ T at h
          rw [s.perm.2] at h
          exact hit h
        let s' := deleteCycle s i
        have hsub : T ⊆ s'.active := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun e => hjt (by change x = j at e; simpa [e] using hx),
            Finset.mem_erase.mpr ⟨fun e => hit (e ▸ hx),ht hx⟩⟩
        have hlt : s'.active.card < m := by
          rw [← hm]
          change ((s.active.erase i).erase j).card < s.active.card
          exact lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _))
            (Finset.card_erase_lt_of_mem hi)
        have hstep : Step s s' := Step.cycle s i hi hfix
        exact Relation.ReflTransGen.head hstep (ih _ hlt s' rfl T hsub hc)

theorem restrictReach {n : ℕ} (s : State n) (T : Finset (Fin n))
    (ht : T ⊆ s.active) (hc : ∀ x ∈ T, s.perm.1 x ∈ T) :
    Relation.ReflTransGen Step s (restrictActive s T hc) :=
  restrictReach_aux s.active.card s rfl T ht hc

/-- A fixed point followed by a two-cycle yields 132 after deleting other
orbits. -/
theorem fixed_before_cycle {n : ℕ} (p : Inv n) (x y : Fin n)
    (hxy : x<y) (hx : p.1 x=x) (hy : y<p.1 y) : IContains132 p := by
  classical
  let z := p.1 y
  let T : Finset (Fin n) := {x,y,z}
  have hc : ∀ a ∈ T, p.1 a ∈ T := by
    intro a ha
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
    rcases ha with e|e|e
    · subst a
      exact Or.inl hx
    · subst a
      exact Or.inr (Or.inr rfl)
    · subst a
      exact Or.inr (Or.inl (p.2 y))
  let s := restrictActive (initial p) T hc
  refine ⟨s,restrictReach (initial p) T (Finset.subset_univ _) hc,?_⟩
  exact ⟨x,y,z,hxy,hy,rfl,hx,rfl⟩

/-- Two disjoint two-cycles with the first entirely before the second
yield 132: delete other orbits, then collapse the now adjacent first pair. -/
theorem disjoint_cycles_before {n : ℕ} (p : Inv n) (x y : Fin n)
    (hx : x<p.1 x) (hxy : p.1 x<y) (hy : y<p.1 y) : IContains132 p := by
  classical
  let u := p.1 x
  let z := p.1 y
  let T : Finset (Fin n) := {x,u,y,z}
  have hc : ∀ a ∈ T, p.1 a ∈ T := by
    intro a ha
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
    rcases ha with e|e|e|e
    · subst a
      exact Or.inr (Or.inl rfl)
    · subst a
      exact Or.inl (p.2 x)
    · subst a
      exact Or.inr (Or.inr (Or.inr rfl))
    · subst a
      exact Or.inr (Or.inr (Or.inl (p.2 y)))
  let s := restrictActive (initial p) T hc
  have ha : Adjacent s x (s.perm.1 x) := by
    refine ⟨hx,?_⟩
    intro a hA
    change a ∈ T at hA
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hA
    rcases hA with e|e|e|e
    · subst a
      exact fun q => (lt_irrefl _) q.1
    · subst a
      exact fun q => (lt_irrefl _) q.2
    · subst a
      exact fun q => (not_lt_of_ge (le_of_lt hxy)) q.2
    · subst a
      exact fun q => (not_lt_of_ge (le_of_lt (lt_trans hxy hy))) q.2
  have hxs : x ∈ s.active := by change x∈T; simp [T]
  let s' := contractCycle s x
  have hr := restrictReach (initial p) T (Finset.subset_univ _) hc
  refine ⟨s', hr.tail (Step.contract s x hxs ha),?_⟩
  have hxu : x≠u := ne_of_lt hx
  have hyu : y≠u := ne_of_gt hxy
  have hzu : z≠u := ne_of_gt (lt_trans hxy hy)
  have hyx : y≠x := ne_of_gt (lt_trans hx hxy)
  refine ⟨x,y,z,lt_trans hx hxy,hy,?_ ,?_ ,?_⟩
  · change T.erase u = {x,y,z}
    ext a
    simp only [T,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hne,e|e|e|e⟩
      · exact Or.inl e
      · exact False.elim (hne e)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    · rintro (e|e|e)
      · subst a
        exact ⟨hxu,Or.inl rfl⟩
      · subst a
        exact ⟨hyu,Or.inr (Or.inr (Or.inl rfl))⟩
      · subst a
        exact ⟨hzu,Or.inr (Or.inr (Or.inr rfl))⟩
  · exact cutCycle_at_left p x
  · exact cutCycle_other p x y hyx hyu

/-- The converse structural implication (the characterization in the
proof of FHT Proposition 4.2). -/
theorem avoids_initial_good {n : ℕ} (p : Inv n) (h : IAvoid132 p) : Good (initial p) := by
  intro x hx y hy hxy hys
  change y < p.1 y at hys
  change x < p.1 x
  by_contra hn
  have hle : p.1 x ≤ x := le_of_not_gt hn
  rcases eq_or_lt_of_le hle with he | hlt
  · exact h (fixed_before_cycle p x y hxy he hys)
  · have hs : p.1 x < p.1 (p.1 x) := by rwa [p.2]
    have hsep : p.1 (p.1 x) < y := by rw [p.2]; exact hxy
    exact h (disjoint_cycles_before p (p.1 x) y hs hsep hys)

/-- The downward-closed set of smaller endpoints is exactly a prefix. -/
theorem good_iff_prefix {n : ℕ} (p : Inv n) :
    Good (initial p) ↔ ∃ k : Fin (n+1), PrefixAt k p := by
  classical
  constructor
  · intro hg
    let S : Finset (Fin n) := univ.filter (fun x => x<p.1 x)
    have hcard : S.card ≤ n := by
      have hh := Finset.card_le_card (Finset.subset_univ S)
      simpa using hh
    refine ⟨⟨S.card,Nat.lt_succ_of_le hcard⟩,?_⟩
    intro x
    exact (Fin.lt_card_filter_univ_iff_apply_of_imp (fun x => x<p.1 x)
      (fun a b hab ha => by
        rcases lt_or_eq_of_le hab with hlt | he
        · exact hg b (Finset.mem_univ _) a (Finset.mem_univ _) hlt ha
        · simpa [he] using ha)).symm
  · rintro ⟨k,hk⟩ x hx y hy hxy hys
    apply (hk x).2
    have hh := (hk y).1 hys
    exact lt_trans hxy hh

theorem avoids_iff_prefix {n : ℕ} (p : Inv n) :
    IAvoid132 p ↔ ∃ k : Fin (n+1), PrefixAt k p :=
  ⟨fun h => (good_iff_prefix p).mp (avoids_initial_good p h),
   fun h => initial_good_avoids p ((good_iff_prefix p).mpr h)⟩

end
end FHT
