import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
open TopologicalSpace Set Filter Topology Metric
namespace Mixed
variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y]
lemma separable_surj (hc : ∀ S : Set (Set E), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) (f : E → Y) (hf : Continuous f)
    (hs : Function.Surjective f) : SeparableSpace Y := by
  classical
  have net (r : ℝ) (hr : 0 < r) : ∃ s : Set Y, s.Countable ∧ ∀ y, ∃ z ∈ s, dist y z < r := by
    let P : Set (Set Y) := {s | s.Pairwise (fun x y => r ≤ dist x y)}
    have chain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
      intro c hcp hch
      refine ⟨⋃₀ c,?_,fun s h => subset_sUnion_of_mem h⟩
      intro x hx y hy hxy
      obtain ⟨s,hs,hx⟩ := mem_sUnion.mp hx
      obtain ⟨t,ht,hy⟩ := mem_sUnion.mp hy
      rcases hch.total hs ht with h|h
      · exact hcp ht (h hx) hy hxy
      exact hcp hs hx (h hy) hxy
    obtain ⟨s,hm,hmx⟩ := zorn_subset P chain
    let B := fun x => f ⁻¹' ball x (r/2)
    have ho (x : Y) : IsOpen (B x) ∧ (B x).Nonempty := by
      obtain ⟨w,hw⟩ := hs x
      exact ⟨isOpen_ball.preimage hf,w,show dist (f w) x < r/2 by rw [hw,dist_self]; linarith⟩
    have hd : s.PairwiseDisjoint B := by
      intro x hx y hy hxy
      refine disjoint_left.mpr fun z hz hw => ?_
      change dist (f z) x < r/2 at hz
      change dist (f z) y < r/2 at hw
      have h : r ≤ dist x y := hm hx hy hxy
      linarith [dist_triangle x (f z) y,dist_comm x (f z)]
    have count : (B '' s).Countable := by
      apply hc
      · rintro _ ⟨x,_,rfl⟩; exact ho x
      · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
        exact hd hx hy (fun e => h (congrArg B e))
    have inj : InjOn B s := by
      intro x hx y hy he
      by_contra ne
      obtain ⟨w,hw⟩ := (ho x).2
      exact disjoint_left.mp (hd hx hy ne) hw (he ▸ hw)
    refine ⟨s,(mapsTo_image B s).countable_of_injOn inj count,?_⟩
    intro y
    by_contra! h
    have hy : insert y s ∈ P := by
      intro a ha b hb hn
      rcases mem_insert_iff.mp ha with hya|ha
      · rcases mem_insert_iff.mp hb with hyb|hb
        · exact (hn (hya.trans hyb.symm)).elim
        · rw [hya]; exact h b hb
      · rcases mem_insert_iff.mp hb with hyb|hb
        · rw [hyb,dist_comm]; exact h a ha
        · exact hm ha hb hn
    have hys : y ∈ s := hmx hy (subset_insert y s) (mem_insert y s)
    exact (not_lt_of_ge (h y hys)) (by simpa using hr)
  choose s hcount hnet using fun n : ℕ => net (1/((n:ℝ)+1)) (by positivity)
  refine ⟨⋃ n, s n,countable_iUnion hcount,fun y => Metric.mem_closure_iff.mpr ?_⟩
  intro ε he
  obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
    (eventually_lt_nhds he)).exists
  obtain ⟨z,hz,hzy⟩ := hnet n y
  exact ⟨z,mem_iUnion.mpr ⟨n,hz⟩,hzy.trans hn⟩
end Mixed
