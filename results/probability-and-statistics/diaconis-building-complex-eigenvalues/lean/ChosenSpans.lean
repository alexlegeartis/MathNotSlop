import GraphProjection

namespace DB
open Function
noncomputable section

def generators : Choice→List Code
  | 0 => [1,10]
  | 1 => [1,6,10]
  | 2 => [2,4]
  | 3 => [3,12]

def xorSums : List Code→List Code
  | [] => [0]
  | a::xs => xorSums xs ++ (xorSums xs).map (xorCode a)

def genSet (xs:List Code) : Set V := decode '' {a | a∈xs}

theorem genSet_tail (a:Code) (xs:List Code) : genSet xs ⊆ genSet (a::xs) := by
  rintro v ⟨b,hb,rfl⟩
  exact ⟨b,List.mem_cons_of_mem _ hb,rfl⟩

theorem xorSums_in_span (xs:List Code) (v:Code) (hv:v∈xorSums xs) :
    decode v∈Submodule.span (ZMod 2) (genSet xs) := by
  induction xs generalizing v with
  | nil =>
    have h:v=0:=by simpa [xorSums] using hv
    rw [h,decode_zero]
    exact Submodule.zero_mem _
  | cons a xs ih =>
    change v∈xorSums xs++(xorSums xs).map (xorCode a) at hv
    have hsub:=Submodule.span_mono (R:=ZMod 2) (genSet_tail a xs)
    rcases List.mem_append.mp hv with hv|hv
    · exact hsub (ih _ hv)
    · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hv
      rw [decode_xor]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨a,List.mem_cons_self,rfl⟩) (hsub (ih _ hb))

theorem generators_in_mask : ∀ c:Choice, ∀a:Code, a∈generators c→inMask (selected c) a := by decide
theorem mask_in_xorSums : ∀ c:Choice, ∀a:Code, inMask (selected c) a→a∈xorSums (generators c) := by decide

/-- The selected four masks denote exactly the four spans in the
original statement, not merely arbitrary subspaces of the right dimension. -/
theorem selected_span (c:Choice) :
    maskModule (selected c) (selected_valid c).1=
      Submodule.span (ZMod 2) (genSet (generators c)) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨a,rfl⟩:=decode_surj v
    exact xorSums_in_span _ _ (mask_in_xorSums c a ((mask_decode (selected_valid c).1 a).1 hv))
  · apply Submodule.span_le.mpr
    rintro v ⟨a,ha,rfl⟩
    exact (mask_decode (selected_valid c).1 a).2 (generators_in_mask c a ha)

end
end DB
