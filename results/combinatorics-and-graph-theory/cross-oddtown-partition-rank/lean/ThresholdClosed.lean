import Threshold
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

theorem pascal_parity (b s : ℕ) :
    (∑ j ∈ range (s+1), (Nat.choose (b+1) j : ZMod 2)) = (Nat.choose b s : ZMod 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
    have h2 : (2:ZMod 2)=0 := by decide
    calc _ = (2:ZMod 2) * (b.choose s : ZMod 2) + (b.choose (s+1) : ZMod 2) := by ring
         _ = _ := by rw [h2,zero_mul,zero_add]

theorem cutoff_sum (b ell t : ℕ) (hb : 1≤b) :
    (∑ j ∈ range (b+1), (if ell+j<t then (b.choose j : ZMod 2) else 0)) =
      if ell<t then ((b-1).choose (t-1-ell) : ZMod 2) else 0 := by
  classical
  by_cases h : ell<t
  · rw [if_pos h]
    let s := t-1-ell
    have hh : ∀ j : ℕ, ell+j<t ↔ j≤s := by intro j; dsimp [s]; omega
    simp only [hh]
    have he : (∑ j ∈ range (b+1), (if j≤s then (b.choose j : ZMod 2) else 0)) =
        ∑ j ∈ range (s+1), (b.choose j : ZMod 2) := by
      by_cases hsb : s≤b
      · rw [← sum_filter]
        have hf : (range (b+1)).filter (·≤s) = range (s+1) := by ext j; simp; omega
        rw [hf]
      · have hb' : b≤s := by omega
        have h1 : (range (b+1)).filter (·≤s) = range (b+1) := by ext j; simp; omega
        rw [← sum_filter,h1]
        apply Finset.sum_subset (range_mono (by omega))
        intro j hj hnot
        have hj' : b<j := by simpa [mem_range] using hnot
        rw [Nat.choose_eq_zero_of_lt hj',Nat.cast_zero]
    rw [he]
    obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le hb
    -- use b=b'+1 rather than b predecessor
    simpa [Nat.add_comm] using pascal_parity b' s
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (by omega)

theorem threshold_coefficient_closed {k t : ℕ} (P : Part k) (hb : 1≤bcount P) :
    coeff (thresholdProfile k t) P =
      if P.parts.card<t then (((bcount P-1).choose (t-1-P.parts.card)) : ZMod 2) else 0 := by
  rw [threshold_coefficient_sum,cutoff_sum _ _ _ hb]

theorem block_bounds {k : ℕ} (P : Part k) :
    bcount P ≤ P.parts.card ∧ P.parts.card+bcount P≤k := by
  classical
  refine ⟨card_filter_le _ _,?_⟩
  have hh (B : Finset (Fin k)) (hB : B∈P.parts) :
      1 + (if 2≤B.card then 1 else 0) ≤ B.card := by
    have hpos := card_pos.mpr (P.nonempty_of_mem_parts hB)
    split_ifs <;> omega
  have hs := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole,
      P.sum_card_parts,card_univ,Fintype.card_fin] at hs
  simpa [bcount,nonBlocks] using hs

noncomputable def shapeEquiv (k ell b : ℕ) (h : ell+b≤k) :
    Fin ell ⊕ (Fin b ⊕ Fin (k-ell-b)) ≃ Fin k :=
  Fintype.equivOfCardEq (by simp; omega)

def shapeLabels (ell b u : ℕ) (h : 1≤b) (hbl : b≤ell) :
    Fin ell ⊕ (Fin b ⊕ Fin u) → Fin ell
  | Sum.inl j => j
  | Sum.inr (Sum.inl j) => Fin.castLE hbl j
  | Sum.inr (Sum.inr _) => ⟨0,by omega⟩

noncomputable def shapeTuple (k ell b : ℕ) (hb : 1≤b) (hbl : b≤ell) (hk : ell+b≤k) :
    Fin k → Fin ell :=
  shapeLabels ell b (k-ell-b) hb hbl ∘ (shapeEquiv k ell b hk).symm

theorem fiber_mem {k m : ℕ} (i : Fin k→Fin m) (a : Fin k) :
    (equalityPart i).part a = univ.filter (fun x => i x = i a) := by
  classical
  ext x
  simp [mem_equalityPart,eq_comm]

def fibers {k m : ℕ} (i : Fin k→Fin m) (j : Fin m) : Finset (Fin k) :=
  univ.filter (fun x => i x=j)

theorem fibers_injective {k m : ℕ} (i : Fin k→Fin m) (hs : Function.Surjective i) :
    Function.Injective (fibers i) := by
  intro j j' he
  obtain ⟨a,ha⟩ := hs j
  have h : a∈fibers i j := by simp [fibers,ha]
  rw [he] at h
  have hh : i a=j' := (mem_filter.mp h).2
  exact ha.symm.trans hh

theorem parts_fibers {k m : ℕ} (i : Fin k→Fin m) :
    (equalityPart i).parts = (univ.image i).image (fibers i) := by
  classical
  ext B
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (equalityPart i).nonempty_of_mem_parts h
    have hh : B=fibers i (i a) := ((equalityPart i).part_eq_of_mem h ha).symm.trans (fiber_mem i a)
    exact mem_image.mpr ⟨i a,mem_image.mpr ⟨a,mem_univ _,rfl⟩,hh.symm⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    rw [← show (equalityPart i).part a = fibers i (i a) from fiber_mem i a]
    exact (equalityPart i).part_mem.mpr (mem_univ a)

theorem labelsCard {k m : ℕ} (i : Fin k→Fin m) :
    (equalityPart i).parts.card = (Finset.univ.image i).card := by
  rw [parts_fibers,card_image_of_injOn]
  intro j hj j' hj' he
  obtain ⟨a,_,ha⟩ := mem_image.mp hj
  have h : a∈fibers i j := mem_filter.mpr ⟨mem_univ _,ha⟩
  rw [he] at h
  exact ha.symm.trans (mem_filter.mp h).2

theorem shape_exists (k ell b : ℕ) (hb : 1≤b) (hbl : b≤ell) (hk : ell+b≤k) :
    ∃ P : Part k, P.parts.card=ell ∧ bcount P=b := by
  classical
  let E := shapeEquiv k ell b hk
  let i := shapeTuple k ell b hb hbl hk
  have hleft (j : Fin ell) : i (E (Sum.inl j)) = j := by simp [i,shapeTuple,E,shapeLabels]
  have hright (j : Fin b) : i (E (Sum.inr (Sum.inl j))) = Fin.castLE hbl j := by
    simp [i,shapeTuple,E,shapeLabels]
  have hs : Function.Surjective i := fun j => ⟨E (Sum.inl j),hleft j⟩
  let P := equalityPart i
  have hlarge (j : Fin ell) : 2≤(fibers i j).card ↔ j.val < b := by
    constructor
    · intro H
      by_contra hn
      have hh : fibers i j ⊆ {E (Sum.inl j)} := by
        intro a ha
        have he : i a=j := (mem_filter.mp ha).2
        obtain ⟨x,rfl⟩ := E.surjective a
        rcases x with (u| (u|u))
        · rw [hleft] at he
          subst u
          exact mem_singleton_self _
        · rw [hright] at he
          have hv : u.val=j.val := congrArg Fin.val he
          omega
        · have hz : i (E (Sum.inr (Sum.inr u))) = ⟨0,by omega⟩ := by
            simp [i,shapeTuple,E,shapeLabels]
          rw [hz] at he
          have hv : j.val=0 := (congrArg Fin.val he).symm
          omega
      have hc := card_le_card hh
      simp only [card_singleton] at hc
      omega
    · intro h
      let u : Fin b := ⟨j.val,h⟩
      have he : Fin.castLE hbl u=j := Fin.ext rfl
      have hh : ({E (Sum.inl j),E (Sum.inr (Sum.inl u))} : Finset (Fin k)) ⊆ fibers i j := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _,hleft j⟩
        · exact mem_filter.mpr ⟨mem_univ _,(hright u).trans he⟩
      have hc := card_le_card hh
      rw [card_pair (by intro he; have hh := E.injective he; cases hh)] at hc
      exact hc
  refine ⟨P,?_,?_⟩
  · have he : univ.image i = (univ : Finset (Fin ell)) := eq_univ_of_forall (fun j => mem_image.mpr ⟨E (Sum.inl j),mem_univ _,hleft j⟩)
    simp [P,labelsCard,he]
  · have hf : (nonBlocks P) = (univ : Finset (Fin b)).image (fun u => fibers i (Fin.castLE hbl u)) := by
      ext B
      simp only [nonBlocks,mem_filter,mem_image,mem_univ,true_and,P,parts_fibers]
      constructor
      · rintro ⟨⟨j,_,rfl⟩,h⟩
        have hh := (hlarge j).mp h
        exact ⟨⟨j.val,hh⟩,by congr 1⟩
      · rintro ⟨u,rfl⟩
        refine ⟨⟨Fin.castLE hbl u,hs _,rfl⟩,?_⟩
        exact (hlarge _).mpr u.isLt
    rw [bcount,hf,card_image_of_injective]
    · simp
    · intro u v he
      exact (Fin.castLE_injective hbl) (fibers_injective i hs he)

end CrossOddtown

