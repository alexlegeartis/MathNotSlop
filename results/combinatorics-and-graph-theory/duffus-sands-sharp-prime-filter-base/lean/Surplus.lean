import Base
noncomputable section
open Finset Set Function
open scoped BigOperators Classical
namespace DS
variable {α : Type*} [Fintype α] [PartialOrder α]

def hasAbove (a : α) (I : Finset α) : Prop := ∃ b∈I,a<b
def missing (a : α) : Finset (Finset α) := (ideals α).filter (a∉·)
def clean (a : α) : Finset (Finset α) := (ideals α).filter (fun I=>a∈I ∧ ¬hasAbove a I)
def excess (a : α) : Finset (Finset α) := (ideals α).filter (hasAbove a)

theorem above_mem {a : α} {I : Finset α} (hI : Down I) (h : hasAbove a I) : a∈I := by
  obtain ⟨b,hb,hab⟩ := h
  exact hI b hb a hab.le
theorem insert_min_down {a : α} (ha : a∈mins α) {I : Finset α} (hI : Down I) :
    Down (insert a I) := by
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact Finset.mem_insert.mpr (Or.inl (mem_mins.mp ha y hy))
  · exact Finset.mem_insert_of_mem (hI x hx y hy)
theorem erase_clean_down {a : α} {I : Finset α} (hI : Down I) (hc : ¬hasAbove a I) :
    Down (I.erase a) := by
  intro x hx y hy
  obtain ⟨hxa,hxI⟩ := Finset.mem_erase.mp hx
  refine Finset.mem_erase.mpr ⟨?_,hI x hxI y hy⟩
  intro he; subst y
  exact hc ⟨x,hxI,lt_of_le_of_ne hy (Ne.symm hxa)⟩

theorem clean_missing_card {a : α} (ha : a∈mins α) :
    (clean a).card=(missing a).card := by
  symm
  refine Finset.card_bij' (fun I _=>insert a I) (fun J _=>J.erase a) ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hI
    unfold clean
    apply Finset.mem_filter.mpr
    refine ⟨mem_ideals.mpr (insert_min_down ha (mem_ideals.mp hi)),Finset.mem_insert_self _ _,?_⟩
    rintro ⟨x,hx,hax⟩
    rcases Finset.mem_insert.mp hx with h|h
    · exact lt_irrefl _ (h ▸ hax)
    · exact hm (mem_ideals.mp hi x h a hax.le)
  · intro I hI
    obtain ⟨hi,hp,hc⟩ := Finset.mem_filter.mp hI
    unfold missing
    exact Finset.mem_filter.mpr ⟨mem_ideals.mpr (erase_clean_down (mem_ideals.mp hi) hc),Finset.notMem_erase _ _⟩
  · intro I hI
    rw [Finset.erase_insert (Finset.mem_filter.mp hI).2]
  · intro I hI
    exact Finset.insert_erase ((Finset.mem_filter.mp hI).2.1)

theorem up_card_split (a : α) : up a=(clean a).card+(excess a).card := by
  have he : clean a∪excess a=(ideals α).filter (a∈·) := by
    ext I
    simp only [clean,excess,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hI,ha,_⟩|⟨hI,h⟩)
      · exact ⟨hI,ha⟩
      · exact ⟨hI,above_mem (mem_ideals.mp hI) h⟩
    · rintro ⟨hI,ha⟩
      by_cases h : hasAbove a I
      · exact Or.inr ⟨hI,h⟩
      · exact Or.inl ⟨hI,ha,h⟩
  have hd : Disjoint (clean a) (excess a) := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
  rw [←Finset.card_union_of_disjoint hd,he]
  rfl

theorem count_split (a : α) : up a+(missing a).card=countI α := by
  unfold up missing countI
  exact Finset.card_filter_add_card_filter_not (s:=ideals α) (fun I=>a∈I)
theorem delta_card {a : α} (ha : a∈mins α) : delta a=(excess a).card := by
  have h1 := up_card_split a
  have h2 := count_split a
  have h3 := clean_missing_card ha
  unfold delta
  omega
theorem delta_min_nonneg {a : α} (ha : a∈mins α) : 0≤delta a := by rw [delta_card ha]; positivity
theorem antichain_delta (h : Anti α) (a : α) : delta a=0 := by
  rw [delta_card (mem_mins.mpr (fun b hb=>h b a hb))]
  have he : excess a=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro I hI
    obtain ⟨b,_,hax⟩ := (Finset.mem_filter.mp hI).2
    exact hax.ne (h a b hax.le)
  simp [he]
theorem antichain_score (h : Anti α) (q : ℝ) : score q α=Fintype.card α := by
  simp [score,antichain_delta h]
end DS
