import UniqueBits
open Filter Set Topology
namespace FKHyper
noncomputable section

lemma eventuallyZero_countable : eventuallyZero.Countable := by
  apply Set.Countable.mono eventuallyZero_subset
  exact Set.countable_iUnion (fun N => Set.countable_range (padBit N))

lemma real_countable_meagre {s : Set ℝ} (h : s.Countable) : IsMeagre s := by
  have H := isMeagre_biUnion (f:=fun r : ℝ => {r}) h (by
    intro r hr
    apply IsNowhereDense.isMeagre
    change interior (closure ({r}:Set ℝ)) = ∅
    rw [closure_singleton,interior_singleton])
  simpa using H

def ambiguousValues : Set ℝ := binaryReal '' eventuallyZero

lemma ambiguous_meagre : IsMeagre ambiguousValues :=
  real_countable_meagre (eventuallyZero_countable.image _)

lemma binaryReal_image_nowhereDense {S : Set Bits} (hS : IsNowhereDense S) :
    IsNowhereDense (binaryReal '' S) := by
  have hc : IsClosed (binaryReal '' closure S) :=
    (isClosed_closure.isCompact.image binaryReal_continuous).isClosed
  have HS : closure (binaryReal '' S) ⊆ binaryReal '' closure S :=
    closure_minimal (image_mono subset_closure) hc
  change interior (closure (binaryReal '' S)) = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro r hr
  let V := binaryReal ⁻¹' interior (closure (binaryReal '' S))
  have ho : IsOpen V := isOpen_interior.preimage binaryReal_continuous
  obtain ⟨x,hx,he⟩ := HS (interior_subset hr)
  have hn : V.Nonempty := ⟨x,by change binaryReal x∈interior (closure (binaryReal '' S)); rwa [he]⟩
  have sub : V ⊆ closure S ∪ binaryReal ⁻¹' ambiguousValues := by
    intro y hy
    by_cases h : binaryReal y∈ambiguousValues
    · exact Or.inr h
    · obtain ⟨z,hz,hzy⟩ := HS (interior_subset hy)
      have hy' : y∉eventuallyZero := fun h' => h ⟨y,h',rfl⟩
      have hz' : z∉eventuallyZero := fun h' => h ⟨z,h',hzy⟩
      exact Or.inl (by rw [binaryReal_injOn hy' hz' hzy.symm]; exact hz)
  exact (not_isMeagre_of_isOpen ho hn)
    ((hS.closure.isMeagre.union (binaryReal_pull ambiguous_meagre)).mono sub)

lemma binaryReal_image_meagre {D : Set Bits} (h : IsMeagre D) :
    IsMeagre (binaryReal '' D) := by
  obtain ⟨S,hS,hc,hs⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
  refine isMeagre_iff_countable_union_isNowhereDense.mpr
    ⟨(fun t=>binaryReal '' t) '' S,?_,hc.image _,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact binaryReal_image_nowhereDense (hS t ht)
  · rintro r ⟨x,hx,rfl⟩
    obtain ⟨t,ht,hxt⟩ := hs hx
    exact ⟨_,⟨t,ht,rfl⟩,⟨x,hxt,rfl⟩⟩

/-- Although the historical binary-decimal coding is not a homeomorphism
at dyadic endpoints, it preserves category in both directions. -/
theorem historical_category_iff (D : Set Bits) :
    IsMeagre (binaryReal '' (D \ eventuallyZero)) ↔ IsMeagre D := by
  constructor
  · intro hm
    by_contra hn
    exact real_nonmeagre hn hm
  · intro h
    exact binaryReal_image_meagre (h.mono Set.diff_subset)

lemma binaryReal_tendsto_residual :
    Tendsto binaryReal (residual Bits) (residual ℝ) := by
  intro s hs
  have H : IsMeagre sᶜ := by simpa [IsMeagre] using hs
  simpa [IsMeagre] using binaryReal_pull H

lemma image_nonterminating_preimage (D : Set Bits) {x : Bits} (hx : x∉eventuallyZero) :
    x∈D ↔ binaryReal x∈binaryReal '' (D \ eventuallyZero) := by
  constructor
  · intro h
    exact ⟨x,⟨h,hx⟩,rfl⟩
  · rintro ⟨y,hy,he⟩
    rw [binaryReal_injOn hx hy.2 he.symm]
    exact hy.1

lemma historical_BP_pull (D : Set Bits)
    (h : BaireMeasurableSet (binaryReal '' (D \ eventuallyZero))) :
    BaireMeasurableSet D := by
  obtain ⟨U,hu,hU⟩ := h.residualEq_isOpen
  apply BaireMeasurableSet.iff_residualEq_isOpen.mpr
  refine ⟨binaryReal ⁻¹' U,hu.preimage binaryReal_continuous,?_⟩
  rw [Filter.eventuallyEq_set] at hU ⊢
  filter_upwards [binaryReal_tendsto_residual.eventually hU,eventuallyZero_meagre] with x hx h'
  exact (image_nonterminating_preimage D h').trans hx

end
end FKHyper
