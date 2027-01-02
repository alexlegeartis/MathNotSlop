import Scope
namespace RationalSeq
open Set Filter Topology
lemma bits_preperfect : Preperfect FBits := by
  apply preperfect_iff_nhds.mpr
  intro x hx U hu
  let y : ℕ → C := fun n i => if i=n then !(x i) else x i
  have ht : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_gt_atTop i).mono fun j hj => by simp [y,ne_of_lt hj]
  obtain ⟨n,hn⟩ := (ht.eventually hu).exists
  refine ⟨y n,⟨hn,?_⟩,?_⟩
  · have h : {j | x j = true}.Finite := hx
    apply (h.insert n).subset
    intro j hj
    by_cases e : j=n
    · exact Or.inl e
    · exact Or.inr (by simpa [y,e] using (show y n j = true from hj))
  · intro e
    have h := congrFun e n
    cases b : x n <;> simp [y,b] at h
def SierpinskiInput : Prop :=
  ∀ B : Set C, B.Countable → B.Nonempty → Preperfect B → Nonempty (ℚ ≃ₜ ↥B)
lemma model (hs : SierpinskiInput) : Nonempty (ℚ ≃ₜ ↥FBits) :=
  hs _ bits_countable ⟨fun _ => false,by simp [FBits,FiniteBits]⟩ bits_preperfect
end RationalSeq
