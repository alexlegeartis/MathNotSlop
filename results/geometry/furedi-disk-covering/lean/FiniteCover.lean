import RootCover
import Mathlib.Data.List.Sort
namespace OSP.Furedi

theorem cover_big_disk {r : ℝ} {rs : List ℝ} (hr : 1≤r) :
    Coverable (r::rs) unitDisk := by
  have hc : Coverable [r] unitDisk := by
    refine ⟨[⟨(0,0),r⟩],rfl,?_⟩
    intro x hx
    refine ⟨_,List.mem_singleton_self _,?_⟩
    unfold unitDisk at hx
    simp [sqdist]
    linarith [sq_nonneg (r-1)]
  simpa using hc.add_unused rs

theorem finite_cover_sorted_at_least_four (rects : RectangleSources)
    (two : TwoCapSource) (fekete : FeketeSmallRect)
    (rs : List ℝ) (hlen : 4≤rs.length)
    (hs : rs.Pairwise (·≥·)) (h0 : ∀ r ∈ rs, 0≤r) (hw : certifiedMass≤weights rs) :
    Coverable rs unitDisk := by
  rcases rs with _|⟨r,_|⟨s,_|⟨t,_|⟨u,tail⟩⟩⟩⟩ <;> try (simp at hlen)
  by_cases hh : 1≤r
  · exact cover_big_disk hh
  have e01 : s≤r := (List.pairwise_cons.mp hs).1 _ (by simp)
  have ht := (List.pairwise_cons.mp hs).2
  have e12 : t≤s := (List.pairwise_cons.mp ht).1 _ (by simp)
  have hu := (List.pairwise_cons.mp ht).2
  have e23 : u≤t := (List.pairwise_cons.mp hu).1 _ (by simp)
  have hv := (List.pairwise_cons.mp hu).2
  exact sorted_four_cover rects two fekete r s t u tail (le_of_not_ge hh) e01 e12 e23
    (h0 u (by simp)) (fun w hm => ⟨h0 w (by simp [hm]),(List.pairwise_cons.mp hv).1 _ hm⟩) hw

/-- All finite families of nonnegative radii with squared sum at least 49/20.
The only geometric inputs are the stated classical rectangle and two-cap results. -/
theorem finite_cover_unit_disk (rects : RectangleSources) (two : TwoCapSource)
    (fekete : FeketeSmallRect) (rs : List ℝ) (h0 : ∀ r ∈ rs, 0≤r)
    (hw : certifiedMass≤weights rs) : Coverable rs unitDisk := by
  let ps := (0:ℝ)::0::0::0::rs
  let sorted := ps.mergeSort (·≥·)
  have per : sorted.Perm ps := List.mergeSort_perm _ _
  have hx : ∀ r ∈ sorted, 0≤r := by
    intro r hr
    have hm := per.subset hr
    have e : r=0 ∨ r∈rs := by simpa [ps] using hm
    rcases e with rfl|e
    · exact le_rfl
    · exact h0 r e
  have hn : 4≤sorted.length := by rw [per.length_eq]; simp [ps]
  have hs : sorted.Pairwise (·≥·) := List.sortedGE_mergeSort.pairwise
  have ws : weights sorted = weights ps := (per.map (·^2)).sum_eq
  have hws : certifiedMass≤weights sorted := by rw [ws]; simpa [ps,weights] using hw
  have h := finite_cover_sorted_at_least_four rects two fekete sorted hn hs hx hws
  exact cover_pad_zeros (cover_pad_zeros (cover_pad_zeros (cover_pad_zeros (Coverable.permute h per))))

#print axioms finite_cover_unit_disk
end OSP.Furedi
