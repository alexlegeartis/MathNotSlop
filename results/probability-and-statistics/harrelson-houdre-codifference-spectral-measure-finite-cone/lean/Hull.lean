import Pad
open Set
namespace Compression
theorem compact_hull {m : ℕ} {K : Set (E m)} (hk : IsCompact K) (hn : K.Nonempty) :
    IsCompact (convexHull ℝ K) := by
  let I := Fin (2*m+1)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let F : ((I → K) × (I → ℝ)) → E m := fun u => ∑ i, u.2 i • (u.1 i : E m)
  have hc : Continuous F := by unfold F; fun_prop
  have he : convexHull ℝ K = F '' ((Set.univ : Set (I → K)) ×ˢ stdSimplex ℝ I) := by
    ext x
    constructor
    · intro hx
      obtain ⟨z₀,hz₀⟩ := hn
      obtain ⟨z,w,hz,hw,hs,eq⟩ := pad hx z₀ hz₀
      exact ⟨(fun i => ⟨z i,hz i⟩, w), ⟨Set.mem_univ _,hw,hs⟩,eq⟩
    · rintro ⟨⟨z,w⟩,⟨_,hw,hs⟩,rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (t := Finset.univ) (w := w)
        (fun i _ => hw i) hs (fun i _ => subset_convexHull ℝ K (z i).property)
  rw [he]
  exact (isCompact_univ.prod (isCompact_stdSimplex ℝ I)).image hc
end Compression
