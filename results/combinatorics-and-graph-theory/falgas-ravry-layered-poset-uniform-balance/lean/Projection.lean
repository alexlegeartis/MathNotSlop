import Entropy

open Finset BigOperators
namespace Layered

variable {s : ℕ} (n : Fin s → ℕ) (hn : ∀ j, 0 < n j)

def canonical (S : Finset (Fin s)) (c : Code n) : Prop :=
  match c with
  | none => True
  | some p => p.1 ∈ S

noncomputable def canonicalCodes (S : Finset (Fin s)) : Finset (Code n) :=
  open Classical in univ.filter (canonical n S)

theorem mem_canonicalCodes (S : Finset (Fin s)) (c : Code n) :
    c ∈ canonicalCodes n S ↔ canonical n S c := by classical simp [canonicalCodes]

theorem canonical_agrees_inj (S : Finset (Fin s)) (c d : Code n)
    (hc : canonical n S c) (hd : canonical n S d)
    (h : agrees n (whole n S) c d) : c = d := by
  rw [agrees_whole] at h
  cases c with
  | none =>
    cases d with
    | none => rfl
    | some p =>
      rcases p with ⟨j,u⟩
      have hh := h j hd
      rw [labels_none,labels_same] at hh
      exact (u.2 hh.symm).elim
  | some p =>
    rcases p with ⟨i,u⟩
    cases d with
    | none =>
      have hh := h i hc
      rw [labels_same,labels_none] at hh
      exact (u.2 hh).elim
    | some q =>
      rcases q with ⟨j,v⟩
      rcases lt_trichotomy i j with hij | hij | hij
      · have hh := h i hc
        rw [labels_same,labels_before n hij v] at hh
        exact (u.2 hh).elim
      · subst j
        have hh := h i hc
        rw [labels_same,labels_same] at hh
        have huv : u = v := Subtype.ext hh
        subst v; rfl
      · have hh := h j hd
        rw [labels_before n hij u,labels_same] at hh
        exact (v.2 hh.symm).elim

theorem canonical_exists (S : Finset (Fin s)) (c : Code n) :
    ∃ d : Code n, canonical n S d ∧ agrees n (whole n S) c d := by
  classical
  let U := S.filter (fun j => labels n c j ≠ ∅)
  by_cases h : U.Nonempty
  · let i := U.min' h
    have hi := mem_filter.mp (U.min'_mem h)
    refine ⟨some ⟨i,⟨labels n c i,hi.2⟩⟩,hi.1,?_⟩
    rw [agrees_whole]
    intro j hj
    rcases lt_trichotomy j i with hj' | hj' | hj'
    · rw [labels_before n hj']
      by_contra hn
      have hm : j ∈ U := mem_filter.mpr ⟨hj,hn⟩
      exact (not_le_of_gt hj') (U.min'_le j hm)
    · subst j
      rw [labels_same]
    · rw [labels_after n hj', labels_admissible n c i j hj' hi.2]
  · refine ⟨none,trivial,?_⟩
    rw [agrees_whole]
    intro j hj
    rw [labels_none]
    by_contra hn
    exact h ⟨j,mem_filter.mpr ⟨hj,hn⟩⟩

noncomputable def retract (S : Finset (Fin s)) (c : Code n) : Code n :=
  Classical.choose (canonical_exists n S c)

theorem retract_canonical (S : Finset (Fin s)) (c : Code n) :
    canonical n S (retract n S c) := (Classical.choose_spec (canonical_exists n S c)).1

theorem retract_agrees (S : Finset (Fin s)) (c : Code n) :
    agrees n (whole n S) c (retract n S c) := (Classical.choose_spec (canonical_exists n S c)).2

theorem agrees_symm {Q : Finset (Coord n)} {c d : Code n} (h : agrees n Q c d) :
    agrees n Q d c := fun i hi => (h i hi).symm

theorem agrees_trans {Q : Finset (Coord n)} {c d e : Code n}
    (h : agrees n Q c d) (h' : agrees n Q d e) :
    agrees n Q c e := fun i hi => (h i hi).trans (h' i hi)

theorem retract_eq_iff (S : Finset (Fin s)) (c d : Code n) (hd : canonical n S d) :
    retract n S c = d ↔ agrees n (whole n S) c d := by
  constructor
  · intro h; rw [← h]; exact retract_agrees n S c
  · intro h
    exact canonical_agrees_inj n S _ _ (retract_canonical n S c) hd
      (agrees_trans n (agrees_symm n (retract_agrees n S c)) h)

def cut (d : Option (Fin s)) : ℕ := d.elim s Fin.val

noncomputable def gap (S : Finset (Fin s)) (d : Option (Fin s)) : Finset (Fin s) :=
  open Classical in univ.filter (fun i => i.val < cut d ∧ ∀ j ∈ S, j.val < cut d → j < i)

theorem mem_gap (S : Finset (Fin s)) (d : Option (Fin s)) (i : Fin s) :
    i ∈ gap S d ↔ i.val < cut d ∧ ∀ j ∈ S, j.val < cut d → j < i := by
  classical simp [gap]

noncomputable def boundary (d : Option (Fin s)) : Code n :=
  match d with
  | none => none
  | some j => some ⟨j,⟨univ,by
      haveI : Nonempty (Fin (n j)) := ⟨⟨0,hn j⟩⟩
      exact univ_nonempty.ne_empty⟩⟩

noncomputable def block (I : Finset (Fin s)) : Finset (Code n) :=
  open Classical in (I.sigma (fun j => (univ : Finset (NonemptySet (n j))))).image some

theorem mem_block (I : Finset (Fin s)) (i : Fin s) (u : NonemptySet (n i)) :
    some ⟨i,u⟩ ∈ block n I ↔ i ∈ I := by
  classical simp [block]

theorem none_not_mem_block (I : Finset (Fin s)) : none ∉ block n I := by
  classical simp [block]

theorem card_block (I : Finset (Fin s)) : (block n I).card = ∑ j ∈ I, (2^(n j)-1) := by
  classical
  rw [block,card_image_of_injective _ (Option.some_injective _),card_sigma]
  simp [card_nonemptySet]

def gapCount (I : Finset (Fin s)) : ℕ := 1 + ∑ j ∈ I, (2^(n j)-1)

include hn in
theorem boundary_none_fiber (S : Finset (Fin s)) :
    fiber n (whole n S) none = insert none (block n (gap S none)) := by
  classical
  ext c
  cases c with
  | none => simp [mem_fiber,agrees]
  | some p =>
    rcases p with ⟨i,u⟩
    rw [mem_fiber,agrees_whole,mem_insert,mem_block,mem_gap]
    simp only [reduceCtorEq,false_or,cut,Option.elim_none]
    constructor
    · intro h
      refine ⟨i.isLt,?_⟩
      intro j hj hjs
      rcases lt_trichotomy j i with hji | hji | hji
      · exact hji
      · subst j
        have e := h i hj
        rw [labels_none,labels_same] at e
        exact (u.2 e.symm).elim
      · have e := h j hj
        rw [labels_none,labels_after n hji] at e
        haveI : Nonempty (Fin (n j)) := ⟨⟨0,hn j⟩⟩
        exact (univ_nonempty.ne_empty e.symm).elim
    · rintro ⟨_,h⟩ j hj
      rw [labels_none,labels_before n (h j hj j.isLt)]

theorem boundary_some_fiber (S : Finset (Fin s)) (k : Fin s) (hk : k ∈ S) :
    fiber n (whole n S) (boundary n hn (some k)) =
      insert (boundary n hn (some k)) (block n (gap S (some k))) := by
  classical
  let uK : NonemptySet (n k) := ⟨univ,by
    haveI : Nonempty (Fin (n k)) := ⟨⟨0,hn k⟩⟩
    exact univ_nonempty.ne_empty⟩
  change fiber n (whole n S) (some ⟨k,uK⟩) = insert (some ⟨k,uK⟩) (block n (gap S (some k)))
  ext c
  cases c with
  | none =>
    rw [mem_fiber,agrees_whole,mem_insert]
    simp only [reduceCtorEq,false_or,none_not_mem_block]
    constructor
    · intro h
      have e := h k hk
      rw [labels_same,labels_none] at e
      exact uK.2 e
    · exact False.elim
  | some p =>
    rcases p with ⟨i,u⟩
    rw [mem_fiber,agrees_whole,mem_insert,mem_block,mem_gap]
    constructor
    · intro h
      rcases lt_trichotomy i k with hik | hik | hik
      · right
        refine ⟨hik,?_⟩
        intro j hj hjk
        change j.val < k.val at hjk
        rcases lt_trichotomy j i with hji | hji | hji
        · exact hji
        · subst j
          have e := h i hj
          rw [labels_before n hik uK,labels_same] at e
          exact (u.2 e.symm).elim
        · have e := h j hj
          rw [labels_before n hjk uK,labels_after n hji] at e
          haveI : Nonempty (Fin (n j)) := ⟨⟨0,hn j⟩⟩
          exact (univ_nonempty.ne_empty e.symm).elim
      · subst i
        left
        have e := h k hk
        rw [labels_same,labels_same] at e
        have eu : u = uK := Subtype.ext e.symm
        subst u; rfl
      · have e := h k hk
        rw [labels_same,labels_before n hik u] at e
        exact (uK.2 e).elim
    · rintro (h | ⟨hik,h⟩)
      · rw [h]; simp
      · intro j hj
        change i.val < k.val at hik
        rcases lt_trichotomy j k with hjk | hjk | hjk
        · rw [labels_before n hjk uK,labels_before n (h j hj hjk) u]
        · subst j
          rw [labels_same,labels_after n hik]
        · rw [labels_after n hjk uK,labels_after n (lt_trans hik hjk) u]

theorem mixed_fiber (S : Finset (Fin s)) (k : Fin s) (hk : k ∈ S)
    (u : NonemptySet (n k)) (hu : u.1 ≠ univ) :
    fiber n (whole n S) (some ⟨k,u⟩) = {some ⟨k,u⟩} := by
  classical
  ext c
  rw [mem_fiber,agrees_whole,mem_singleton]
  constructor
  · intro h
    have e := h k hk
    cases c with
    | none =>
      rw [labels_same,labels_none] at e
      exact (u.2 e).elim
    | some p =>
      rcases p with ⟨i,v⟩
      rcases lt_trichotomy i k with hik | hik | hik
      · rw [labels_same,labels_after n hik] at e
        exact (hu e).elim
      · subst i
        rw [labels_same,labels_same] at e
        have ev : v = u := Subtype.ext e.symm
        subst v; rfl
      · rw [labels_same,labels_before n hik] at e
        exact (u.2 e).elim
  · rintro rfl; simp

include hn in
theorem card_boundary_none (S : Finset (Fin s)) :
    (fiber n (whole n S) none).card = gapCount n (gap S none) := by
  classical rw [boundary_none_fiber n hn,card_insert_of_notMem (none_not_mem_block n _),card_block,gapCount,Nat.add_comm]

theorem card_boundary_some (S : Finset (Fin s)) (k : Fin s) (hk : k ∈ S) :
    (fiber n (whole n S) (boundary n hn (some k))).card = gapCount n (gap S (some k)) := by
  classical
  rw [boundary_some_fiber n hn S k hk,card_insert_of_notMem,card_block,gapCount,Nat.add_comm]
  change some _ ∉ block n _
  rw [mem_block,mem_gap]
  simp [cut]

end Layered

