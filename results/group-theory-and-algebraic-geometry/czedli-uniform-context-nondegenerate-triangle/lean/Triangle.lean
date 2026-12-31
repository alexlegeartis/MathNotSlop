import Layers

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set Relation
namespace Czedli
namespace Graph
variable {V : Type*} (G : Graph V)

/-- If there is no nondegenerate triangle, the individual intersections
of a closed layer B with neighborhoods of a vertex u imply every finite
intersection. This is the minimal-obstruction argument in induction form. -/
theorem finite_intersection [Fintype V] (hno : ¬G.Triangle)
    (r : V) (n : ℕ) (u : V) (hu : u ∈ G.side (G.layerColor r n))
    (hB : (G.layer r n).Nonempty)
    (hmeet : ∀ v : V, G.adj u v → ∃ b ∈ G.layer r n, G.adj b v) :
    ∀ F : Finset V, (∀ v ∈ F, G.adj u v) →
      ∃ w ∈ G.layer r n, ∀ v ∈ F, G.adj w v := by
  classical
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro hF
    by_cases hbig : 1 < F.card
    · obtain ⟨v₁,h₁,v₂,h₂,hne⟩ := Finset.one_lt_card.mp hbig
      obtain ⟨b,hb,hbv⟩ := ih (F.erase v₁) (Finset.erase_ssubset h₁)
        (fun v hv => hF v (Finset.mem_of_mem_erase hv))
      obtain ⟨d,hd,hdv⟩ := ih (F.erase v₂) (Finset.erase_ssubset h₂)
        (fun v hv => hF v (Finset.mem_of_mem_erase hv))
      obtain ⟨w,hwub,hwud,hwbd⟩ := G.common_of_no_triangle hno hu
        (G.layer_side r n hb) (G.layer_side r n hd)
      have hwB : w ∈ G.layer r n :=
        G.C_layer_subsets r n _ (pair_subset hb hd) hwbd
      refine ⟨w,hwB,?_⟩
      intro v hv
      have hAdj := hF v hv
      have hvc : G.color v = !(G.layerColor r n) :=
        (G.flip hAdj).trans (congrArg Bool.not hu)
      have huN : u ∈ G.neigh v := G.symm hAdj
      by_cases hv₁ : v = v₁
      · have hv₂ : v ≠ v₂ := hv₁ ▸ hne
        have hdN : d ∈ G.neigh v := G.symm (hdv v (Finset.mem_erase.mpr ⟨hv₂,hv⟩))
        exact G.symm (G.c_of_subset_neigh hvc (pair_subset huN hdN) hwud)
      · have hbN : b ∈ G.neigh v := G.symm (hbv v (Finset.mem_erase.mpr ⟨hv₁,hv⟩))
        exact G.symm (G.c_of_subset_neigh hvc (pair_subset huN hbN) hwub)
    · by_cases hFne : F.Nonempty
      · obtain ⟨v,hv⟩ := hFne
        obtain ⟨w,hw,hwv⟩ := hmeet v (hF v hv)
        refine ⟨w,hw,?_⟩
        intro x hx
        have he : x = v := Finset.card_le_one.mp (Nat.le_of_not_gt hbig) x hx v hv
        simpa [he] using hwv
      · obtain ⟨w,hw⟩ := hB
        exact ⟨w,hw,fun v hv => (hFne ⟨v,hv⟩).elim⟩

/-- Strong local form of the 2007 conjecture: one reachable pair of
opposite-colored nonneighbors suffices, even if the ambient incidence
graph is disconnected. Its proof uses the exact C recursion. -/
theorem local_triangle [Fintype V] (hs : G.Subdirect) (hun : G.Uniform)
    {r s : V} (hrs : G.Reach r s) (hsc : G.color s = !G.color r)
    (hnot : ¬G.adj r s) : G.Triangle := by
  classical
  by_contra hno
  let H := G.exists_full hs r
  let m := Nat.find H
  have hm : G.FullWithin r m := Nat.find_spec H
  have hm0 : m ≠ 0 := by
    intro he
    have hh : G.FullWithin r 0 := he ▸ hm
    exact hnot (hh s hrs hsc)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hfull : G.FullWithin r (n+1) := by
    change G.FullWithin r n.succ
    rw [←hn]
    exact hm
  have hprev : ¬G.FullWithin r n := Nat.find_min H (show n < Nat.find H by change n<m; rw [hn]; omega)
  have hex : ∃ u : V, G.Reach r u ∧ u ∈ G.side (G.layerColor r n) ∧ u ∉ G.layer r n := by
    by_contra! h
    exact hprev h
  obtain ⟨u,hur,huc,huB⟩ := hex
  have hmeet : ∀ v : V, G.adj u v → ∃ b ∈ G.layer r n, G.adj b v := by
    intro v huv
    have hvc : v ∈ G.side (G.layerColor r (n+1)) :=
      (G.flip huv).trans (congrArg Bool.not huc)
    exact hfull v (hur.tail huv) hvc
  obtain ⟨w,hw,hall⟩ := G.finite_intersection hno r n u huc
    (G.layer_nonempty hs r n) hmeet (fs (G.neigh u)) (fun v hv => mem_fs.mp hv)
  have hsub : G.neigh u ⊆ G.neigh w := fun v hv => hall v (mem_fs.mpr hv)
  have hcol : G.color u = G.color w := huc.trans (G.layer_side r n hw).symm
  have htw := G.twins_of_subset hun hcol hsub
  exact huB (G.layer_twin r n htw.symm hw)

/-- The theorem of the pinned note: finite connected noncomplete
bipartite graphs with degrees constant separately within the two sides. -/
theorem connected_triangle [Fintype V] (hs : G.Subdirect) (hu : G.Uniform)
    (hc : G.Connected) (hn : ∃ r s : V, G.color s = !G.color r ∧ ¬G.adj r s) :
    G.Triangle := by
  obtain ⟨r,s,hsc,hrs⟩ := hn
  exact G.local_triangle hs hu (hc r s) hsc hrs

/-- In the exact pinned graph statement, connectedness and the two
opposite-colored witnesses imply subdirectness, so no extra assumption
is necessary. -/
theorem connected_triangle_exact [Fintype V] (hu : G.Uniform)
    (hc : G.Connected) (hn : ∃ r s : V, G.color s = !G.color r ∧ ¬G.adj r s) :
    G.Triangle := by
  classical
  obtain ⟨r,s,hsc,hnr⟩ := hn
  have hne : r ≠ s := by
    intro he
    subst s
    cases h : G.color r <;> simp_all
  have hs : G.Subdirect := by
    intro v
    have hw : ∃ w : V, v ≠ w := by
      by_cases hv : v = r
      · exact ⟨s,hv ▸ hne⟩
      · exact ⟨r,hv⟩
    obtain ⟨w,hvw⟩ := hw
    rcases ReflTransGen.cases_head (hc v w) with h | ⟨a,hva,_⟩
    · exact (hvw h).elim
    · exact ⟨a,hva⟩
  exact G.connected_triangle hs hu hc ⟨r,s,hsc,hnr⟩

/-- Decomposition into two nonempty blocks on both sides with no
off-diagonal edge, exactly as in the original context definition. -/
def Decomposable : Prop :=
  ∃ S : Set V,
    (∀ c : Bool, ∃ x ∈ S, G.color x = c) ∧
    (∀ c : Bool, ∃ x ∉ S, G.color x = c) ∧
    (∀ a b : V, G.adj a b → (a ∈ S ↔ b ∈ S))

lemma indecomposable_connected (hs : G.Subdirect) (hi : ¬G.Decomposable) : G.Connected := by
  classical
  intro r s
  by_contra hnot
  let S : Set V := {x | G.Reach r x}
  have hrc : r ∈ S := ReflTransGen.refl
  have hsc : s ∉ S := hnot
  have he : ∀ a b : V, G.adj a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hab
    exact ⟨fun ha => ha.tail hab,fun hb => hb.tail (G.symm hab)⟩
  apply hi
  refine ⟨S,?_,?_,he⟩
  · intro c
    obtain ⟨v,hv⟩ := hs r
    by_cases hr : G.color r = c
    · exact ⟨r,hrc,hr⟩
    · have hcol : (!G.color r) = c := by cases h : G.color r <;> cases c <;> simp_all
      exact ⟨v,(he r v hv).mp hrc,(G.flip hv).trans hcol⟩
  · intro c
    obtain ⟨v,hv⟩ := hs s
    by_cases hcol : G.color s = c
    · exact ⟨s,hsc,hcol⟩
    · have hcol' : (!G.color s) = c := by cases h : G.color s <;> cases c <;> simp_all
      exact ⟨v,fun hh => hsc ((he s v hv).mpr hh),(G.flip hv).trans hcol'⟩

lemma connected_indecomposable (hc : G.Connected) : ¬G.Decomposable := by
  rintro ⟨S,hS,hT,hE⟩
  obtain ⟨r,hr,_⟩ := hS false
  obtain ⟨s,hs,_⟩ := hT false
  apply hs
  exact G.reach_closed (fun ha hab => (hE _ _ hab).mp ha) (hc r s) hr

/-- Original conjecture, with literal indecomposability and no lower
cardinality restriction (the original assumes both sides at least 3). -/
theorem source_conjecture [Fintype V] (hs : G.Subdirect) (hu : G.Uniform)
    (hi : ¬G.Decomposable) (hn : ∃ r s : V, G.color s = !G.color r ∧ ¬G.adj r s) :
    G.Triangle := G.connected_triangle hs hu (G.indecomposable_connected hs hi) hn

end Graph

#print axioms Graph.finite_intersection
#print axioms Graph.local_triangle
#print axioms Graph.connected_triangle
#print axioms Graph.connected_triangle_exact
#print axioms Graph.source_conjecture
end Czedli
