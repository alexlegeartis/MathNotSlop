import Corner
import Weighted

open Finset
namespace Layered

variable {s : ℕ} (n : Fin s → ℕ)

/- Actual ordinal-sum order: two distinct elements are comparable
precisely according to their layer numbers. -/
def posetLE (i j : Coord n) : Prop := i=j ∨ i.1<j.1

theorem posetLE_refl (i : Coord n) : posetLE n i i := Or.inl rfl
theorem posetLE_trans {i j k : Coord n} : posetLE n i j → posetLE n j k → posetLE n i k := by
  rintro (rfl|h) (rfl|h')
  · exact Or.inl rfl
  · exact Or.inr h'
  · exact Or.inr h
  · exact Or.inr (h.trans h')
theorem posetLE_antisymm {i j : Coord n} : posetLE n i j → posetLE n j i → i=j := by
  rintro (rfl|h) (h'|h')
  · rfl
  · rfl
  · exact h'.symm
  · exact (lt_asymm h h').elim

def Antichain (S : Finset (Coord n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, posetLE n i j → i=j

def layerEmbedding (j : Fin s) : Fin (n j) ↪ Coord n :=
  ⟨fun i => ⟨j,i⟩,by intro i k h; exact eq_of_heq (Sigma.mk.inj h).2⟩

noncomputable def antichain (c : Code n) : Finset (Coord n) :=
  match c with
  | none => ∅
  | some ⟨j,u⟩ => u.1.map (layerEmbedding n j)

theorem antichain_valid (c : Code n) : Antichain n (antichain n c) := by
  intro i hi j hj h
  cases c with
  | none => simp [antichain] at hi
  | some p =>
    rcases p with ⟨k,u⟩
    obtain ⟨i',hi',rfl⟩ := mem_map.mp hi
    obtain ⟨j',hj',rfl⟩ := mem_map.mp hj
    rcases h with e|h
    · exact e
    · exact (lt_irrefl k h).elim

theorem upset_bit (c : Code n) (i : Coord n) :
    bit n c i = true ↔ ∃ j ∈ antichain n c, posetLE n j i := by
  classical
  rw [bit_eq_true]
  cases c with
  | none => simp [labels_none,antichain]
  | some p =>
    rcases p with ⟨k,u⟩
    rcases i with ⟨j,v⟩
    rcases lt_trichotomy j k with hjk|hjk|hjk
    · rw [labels_before n hjk]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨z,hz,h⟩
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      rcases h with e|h
      · exact (ne_of_lt hjk) (congrArg Sigma.fst e).symm
      · exact lt_asymm hjk h
    · subst j
      rw [labels_same]
      constructor
      · intro hv
        exact ⟨⟨k,v⟩,mem_map.mpr ⟨v,hv,rfl⟩,Or.inl rfl⟩
      · rintro ⟨z,hz,h⟩
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
        rcases h with e|h
        · have e' : w=v := (layerEmbedding n k).injective e
          simpa [e'] using hw
        · exact (lt_irrefl k h).elim
    · rw [labels_after n hjk]
      simp only [mem_univ,true_iff]
      obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr u.2
      exact ⟨⟨k,w⟩,mem_map.mpr ⟨w,hw,rfl⟩,Or.inr hjk⟩

theorem antichain_injective : Function.Injective (antichain n) := by
  intro c d h
  apply labels_injective n
  funext j
  ext i
  have hh : bit n c ⟨j,i⟩ = true ↔ bit n d ⟨j,i⟩ = true := by
    rw [upset_bit,upset_bit,h]
  simpa [bit] using hh

theorem antichain_surjective (S : Finset (Coord n)) (h : Antichain n S) :
    ∃ c : Code n, antichain n c = S := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨i,hi⟩ := hn
    rcases i with ⟨j,v⟩
    let V : Finset (Fin (n j)) := univ.filter (fun v => (⟨j,v⟩ : Coord n) ∈ S)
    have hV : V ≠ ∅ := nonempty_iff_ne_empty.mp ⟨v,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    refine ⟨some ⟨j,⟨V,hV⟩⟩,?_⟩
    ext k
    constructor
    · intro hk
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hk
      exact (mem_filter.mp hw).2
    · intro hk
      rcases k with ⟨l,w⟩
      have he : l=j := by
        rcases lt_trichotomy l j with hh|hh|hh
        · exact congrArg Sigma.fst (h ⟨l,w⟩ hk ⟨j,v⟩ hi (Or.inr hh))
        · exact hh
        · exact (congrArg Sigma.fst (h ⟨j,v⟩ hi ⟨l,w⟩ hk (Or.inr hh))).symm
      subst l
      exact mem_map.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
  · exact ⟨none,(not_nonempty_iff_eq_empty.mp hn).symm⟩

noncomputable def antichainEquiv :
    Code n ≃ {S : Finset (Coord n) // Antichain n S} :=
  Equiv.ofBijective (fun c => ⟨antichain n c,antichain_valid n c⟩)
    ⟨fun _ _ h => antichain_injective n (congrArg Subtype.val h),
     fun S => by obtain ⟨c,hc⟩ := antichain_surjective n S.1 S.2
                 exact ⟨c,Subtype.ext hc⟩⟩

noncomputable def shadow (Q : Finset (Coord n)) (c : Code n) : Finset (Coord n) :=
  open Classical in Q.filter (fun i => bit n c i = true ∧
    ∀ j ∈ Q, bit n c j = true → ¬ (j.1 < i.1))

theorem shadow_generates (Q : Finset (Coord n)) (c : Code n) (i : Coord n) (hi : i∈Q) :
    bit n c i = true ↔ ∃ j ∈ shadow n Q c, posetLE n j i := by
  classical
  constructor
  · intro hb
    let R := Q.filter (fun i => bit n c i = true)
    have hR : R.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hb⟩⟩
    obtain ⟨z,hz,hmin⟩ := R.exists_min_image (fun z => z.1) hR
    have hz' := mem_filter.mp hz
    have hzs : z∈shadow n Q c := mem_filter.mpr ⟨hz'.1,hz'.2,
      fun j hj hjb => not_lt_of_ge (hmin j (mem_filter.mpr ⟨hj,hjb⟩))⟩
    have hle := hmin i (mem_filter.mpr ⟨hi,hb⟩)
    rcases eq_or_lt_of_le hle with he|hlt
    · refine ⟨i,mem_filter.mpr ⟨hi,hb,?_⟩,Or.inl rfl⟩
      intro j hj hjb
      rw [← he]
      exact not_lt_of_ge (hmin j (mem_filter.mpr ⟨hj,hjb⟩))
    · exact ⟨z,hzs,Or.inr hlt⟩
  · rintro ⟨j,hj,h⟩
    have hjb := (mem_filter.mp hj).2.1
    obtain ⟨z,hz,hzj⟩ := (upset_bit n c j).mp hjb
    exact (upset_bit n c i).mpr ⟨z,hz,posetLE_trans n hzj h⟩

theorem shadow_agrees (Q : Finset (Coord n)) (c d : Code n) :
    agrees n Q c d ↔ shadow n Q c = shadow n Q d := by
  classical
  constructor
  · intro h
    ext i
    simp only [shadow,mem_filter]
    constructor
    · rintro ⟨hi,hb,hmin⟩
      exact ⟨hi,(h i hi).symm.trans hb,fun j hj hjb => hmin j hj ((h j hj).trans hjb)⟩
    · rintro ⟨hi,hb,hmin⟩
      exact ⟨hi,(h i hi).trans hb,fun j hj hjb => hmin j hj ((h j hj).symm.trans hjb)⟩
  · intro h i hi
    have he : bit n c i = true ↔ bit n d i = true := by
      rw [shadow_generates n Q c i hi,shadow_generates n Q d i hi,h]
    cases hc : bit n c i <;> cases hd : bit n d i <;> simp [hc,hd] at he ⊢

theorem shadow_valid (Q : Finset (Coord n)) (c : Code n) :
    Antichain n (shadow n Q c) := by
  intro i hi j hj h
  rcases h with e|h
  · exact e
  · have hi' := mem_filter.mp hi
    have hj' := mem_filter.mp hj
    exact (hj'.2.2 i hi'.1 hi'.2.1 h).elim

theorem source_shadow_entropy (Q : Finset (Coord n)) (p : Law (Code n)) :
    entropy n p Q = shannon (pushLaw p (shadow n Q)) :=
  entropy_push n p Q (shadow n Q) (shadow_agrees n Q)

end Layered

