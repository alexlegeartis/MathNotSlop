import Partition
open scoped BigOperators
namespace MS
noncomputable section
open Finset

variable (G : MultiGraph) (B : Finset ℕ)
def touch : Finset ℕ := G.edges.filter fun e=>G.src e∈B ∨ G.dst e∈B
def extEdges : Finset ℕ := G.edges.filter fun e=>G.src e∉B ∧ G.dst e∉B
def innerEdges : Finset ℕ := G.edges.filter fun e=>G.src e∈B ∧ G.dst e∈B
lemma touch_split : touch G B ∪ extEdges G B=G.edges := by
  ext e; simp [touch,extEdges]; tauto
lemma touch_disj : Disjoint (touch G B) (extEdges G B) := by
  apply disjoint_left.mpr; simp only [touch,extEdges,mem_filter]; tauto
lemma touch_cut_split : innerEdges G B ∪ G.cut B=touch G B := by
  ext e; simp [innerEdges,MultiGraph.cut,touch]; tauto
lemma inner_cut_disj : Disjoint (innerEdges G B) (G.cut B) := by
  apply disjoint_left.mpr; simp only [innerEdges,MultiGraph.cut,mem_filter]; tauto

def inV (r v : ℕ) := if v∈B then v else r
def outV (e : ℕ) := if G.src e∈B then G.dst e else G.src e
lemma outV_not {e : ℕ} (he : e∈G.cut B) : outV G B e∉B := by
  obtain ⟨_,h⟩ := mem_filter.mp he
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [outV,h1,h2]
lemma outV_mem {e : ℕ} (he : e∈G.cut B) : outV G B e∈G.vertices\B := by
  refine mem_sdiff.mpr ⟨?_,outV_not G B he⟩
  unfold outV; split; exact G.mem_dst e (mem_filter.mp he).1; exact G.mem_src e (mem_filter.mp he).1
lemma cut_not_ext {e : ℕ} (he : e∈G.cut B) : e∉extEdges G B := by
  unfold MultiGraph.cut at he; unfold extEdges; simp only [mem_filter] at *; tauto

/-- The subgraph inside B with the two exterior cut endpoints identified
    with an anchor r outside B. The old label r is reused. -/
def insideG (r : ℕ) : MultiGraph where
  vertices := insert r B
  edges := touch G B
  src := inV B r ∘ G.src
  dst := inV B r ∘ G.dst
  mem_src e he := by simp [Function.comp_def,inV]; split <;> simp_all
  mem_dst e he := by simp [Function.comp_def,inV]; split <;> simp_all
lemma inside_cut (r : ℕ) {C : Finset ℕ} (hC : C⊆B) (hr : r∉C) :
    (insideG G B r).cut C=G.cut C := by
  have hm (v : ℕ) : inV B r v∈C ↔ v∈C := by
    by_cases h : v∈B
    · simp [inV,h]
    · simp [inV,h,hr,show v∉C from fun hx=>h (hC hx)]
  ext e
  simp only [insideG,MultiGraph.cut,mem_filter,touch,Function.comp_apply,hm]
  constructor <;> intro H
  · tauto
  · have hs : G.src e∈C → G.src e∈B := fun hx=>hC hx
    have hd : G.dst e∈C → G.dst e∈B := fun hx=>hC hx
    tauto

theorem inside_connected {r : ℕ} (hr : r∈G.vertices) (hn : r∉B) (hB : B⊆G.vertices)
    (h : G.Connected) : (insideG G B r).Connected := by
  intro C hC hne hneq
  by_cases hrC : r∈C
  · let D := insert r B\C
    have hd : D⊆B := by
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp hx1 with rfl|hx1
      · exact False.elim (hx2 hrC)
      · exact hx1
    have hdn : D.Nonempty := by
      apply sdiff_nonempty.mpr
      intro hs; exact hneq (Subset.antisymm hC hs)
    have he := h D (hd.trans hB) hdn (fun hh=>hn (hd (hh ▸ hr)))
    have hrD : r∉D := fun hx=>(mem_sdiff.mp hx).2 hrC
    rw [←MultiGraph.cut_compl (insideG G B r) hC]
    exact (inside_cut G B r hd hrD).symm ▸ he
  · have hd : C⊆B := by
      intro x hx
      rcases mem_insert.mp (hC hx) with rfl|hh
      · exact False.elim (hrC hx)
      · exact hh
    rw [inside_cut G B r hd hrC]
    exact h C (hd.trans hB) hne (fun he=>hrC (he ▸ hr))
theorem inside_even {r : ℕ} (hB : B⊆G.vertices) (h : G.EvenCut) : (insideG G B r).EvenCut := by
  intro C hC
  by_cases hrC : r∈C
  · let D := insert r B\C
    have hd : D⊆B := by
      intro x hx; obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp h1 with rfl|h1
      · exact False.elim (h2 hrC)
      · exact h1
    have hrD : r∉D := fun hx=>(mem_sdiff.mp hx).2 hrC
    rw [←MultiGraph.cut_compl (insideG G B r) hC]
    change Even ((insideG G B r).cut D).card
    rw [inside_cut G B r hd hrD]
    exact h D (hd.trans hB)
  · have hd : C⊆B := by
      intro x hx; rcases mem_insert.mp (hC hx) with rfl|hh
      · exact False.elim (hrC hx)
      · exact hh
    rw [inside_cut G B r hd hrC]
    exact h C (hd.trans hB)

/-- Compress B to one edge e joining the exterior endpoints of the two
    cut labels e,f. In particular this can be a loop. -/
def outsideG {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) : MultiGraph where
  vertices := G.vertices\B
  edges := insert e (extEdges G B)
  src := fun k=>if k=e then outV G B e else G.src k
  dst := fun k=>if k=e then outV G B f else G.dst k
  mem_src k hk := by
    rcases mem_insert.mp hk with rfl|hk
    · simpa using outV_mem G B he
    · have hne : k≠e := fun hh=>cut_not_ext G B he (hh ▸ hk)
      have h := mem_filter.mp hk
      simpa [hne] using mem_sdiff.mpr ⟨G.mem_src k h.1,h.2.1⟩
  mem_dst k hk := by
    rcases mem_insert.mp hk with rfl|hk
    · simpa using outV_mem G B hf
    · have hne : k≠e := fun hh=>cut_not_ext G B he (hh ▸ hk)
      have h := mem_filter.mp hk
      simpa [hne] using mem_sdiff.mpr ⟨G.mem_dst k h.1,h.2.2⟩

def common (C : Finset ℕ) := (extEdges G B).filter fun z=> (G.src z∈C ∧ G.dst z∉C) ∨ (G.src z∉C ∧ G.dst z∈C)
def liftCut (e f : ℕ) (C : Finset ℕ) : Finset ℕ := if outV G B e∈C ∧ outV G B f∈C then C∪B else C
lemma common_not_cut {e : ℕ} (he : e∈G.cut B) (C : Finset ℕ) : e∉common G B C :=
  fun h=>cut_not_ext G B he (mem_filter.mp h).1
lemma outside_cut_eq {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (C : Finset ℕ) :
    (outsideG G B he hf).cut C = common G B C ∪
      (if (outV G B e∈C ∧ outV G B f∉C) ∨ (outV G B e∉C ∧ outV G B f∈C) then {e} else ∅) := by
  ext z
  change z∈(insert e (extEdges G B)).filter (fun k=>
    ((if k=e then outV G B e else G.src k)∈C ∧ (if k=e then outV G B f else G.dst k)∉C) ∨
    ((if k=e then outV G B e else G.src k)∉C ∧ (if k=e then outV G B f else G.dst k)∈C)) ↔ _
  rw [mem_filter]
  by_cases hz : z=e
  · subst z
    by_cases hc : (outV G B e∈C ∧ outV G B f∉C) ∨ (outV G B e∉C ∧ outV G B f∈C) <;>
      simp [hc,common_not_cut G B he C]
  · by_cases hc : (outV G B e∈C ∧ outV G B f∉C) ∨ (outV G B e∉C ∧ outV G B f∈C) <;>
      simp [hz,hc,common]

lemma lift_mem_outside {e f : ℕ} (C : Finset ℕ) {z : ℕ} (hz : z∉B) :
    z∈liftCut G B e f C ↔ z∈C := by unfold liftCut; split <;> simp [hz]
lemma lift_mem_inside {e f : ℕ} {C : Finset ℕ} {z : ℕ} (hz : z∈B) (hC : C⊆G.vertices\B) :
    z∈liftCut G B e f C ↔ outV G B e∈C ∧ outV G B f∈C := by
  have hn : z∉C := fun h=>(mem_sdiff.mp (hC h)).2 hz
  unfold liftCut; split <;> simp_all
lemma outside_cross_criterion {e f z : ℕ} {C : Finset ℕ} (hC : C⊆G.vertices\B) (hz : z∈G.cut B) :
    z∈G.cut (liftCut G B e f C) ↔
    ((outV G B z∈C ∧ ¬(outV G B e∈C ∧ outV G B f∈C)) ∨
      (outV G B z∉C ∧ (outV G B e∈C ∧ outV G B f∈C))) := by
  obtain ⟨hE,hcut⟩ := mem_filter.mp hz
  rcases hcut with ⟨hs,hd⟩|⟨hs,hd⟩
  · simp only [MultiGraph.cut,mem_filter,hE,true_and,lift_mem_inside G B hs hC,lift_mem_outside G B C hd,outV,hs,if_true]
    tauto
  · simp only [MultiGraph.cut,mem_filter,hE,true_and,lift_mem_inside G B hd hC,lift_mem_outside G B C hs,outV,hs,if_false]

lemma lift_cut_eq {e f : ℕ} (hEF : G.cut B={e,f}) (hne : e≠f) {C : Finset ℕ}
    (hC : C⊆G.vertices\B) : G.cut (liftCut G B e f C) = common G B C ∪
      (if (outV G B e∈C ∧ outV G B f∉C) then {e} else if (outV G B e∉C ∧ outV G B f∈C) then {f} else ∅) := by
  have he : e∈G.cut B := by simp [hEF]
  have hf : f∈G.cut B := by simp [hEF]
  ext z
  by_cases hz : z∈G.cut B
  · have hz' : z=e ∨ z=f := by simpa [hEF] using hz
    have hc : z∉common G B C := common_not_cut G B hz C
    rw [outside_cross_criterion G B hC hz]
    rcases hz' with hze|hzf
    · rw [hze] at hc ⊢
      by_cases heC : outV G B e∈C <;> by_cases hfC : outV G B f∈C <;> simp_all
    · rw [hzf] at hc ⊢
      by_cases heC : outV G B e∈C <;> by_cases hfC : outV G B f∈C <;> simp_all [hne.symm]
  · have hze : z≠e := fun h=>hz (h ▸ he)
    have hzf : z≠f := fun h=>hz (h ▸ hf)
    have hrest : z∉(if outV G B e∈C ∧ outV G B f∉C then ({e}:Finset ℕ) else if outV G B e∉C ∧ outV G B f∈C then {f} else ∅) := by
      split <;> simp_all; split <;> simp_all
    simp only [mem_union,hrest,or_false]
    by_cases hE : z∈G.edges
    · by_cases hs : G.src z∈B <;> by_cases hd : G.dst z∈B
      · simp [MultiGraph.cut,common,extEdges,hE,hs,hd,lift_mem_inside G B hs hC,lift_mem_inside G B hd hC]
      · exact False.elim (hz (mem_filter.mpr ⟨hE,Or.inl ⟨hs,hd⟩⟩))
      · exact False.elim (hz (mem_filter.mpr ⟨hE,Or.inr ⟨hs,hd⟩⟩))
      · simp [MultiGraph.cut,common,extEdges,hE,hs,hd,lift_mem_outside G B C hs,lift_mem_outside G B C hd]
    · simp [MultiGraph.cut,common,extEdges,hE]

lemma outside_cut_card {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (hEF : G.cut B={e,f}) (hne : e≠f)
    {C : Finset ℕ} (hC : C⊆G.vertices\B) : ((outsideG G B he hf).cut C).card=(G.cut (liftCut G B e f C)).card := by
  rw [outside_cut_eq G B he hf,lift_cut_eq G B hEF hne hC]
  have hce := common_not_cut G B he C; have hcf := common_not_cut G B hf C
  by_cases heC : outV G B e∈C <;> by_cases hfC : outV G B f∈C <;> simp [heC,hfC,Finset.union_singleton,hce,hcf]
lemma lift_subset {e f : ℕ} {C : Finset ℕ} (hB : B⊆G.vertices) (hC : C⊆G.vertices\B) :
    liftCut G B e f C⊆G.vertices := by
  unfold liftCut; have h := hC.trans sdiff_subset; split; exact union_subset h hB; exact h
lemma lift_nonempty {e f : ℕ} {C : Finset ℕ} (hn : C.Nonempty) : (liftCut G B e f C).Nonempty := by
  unfold liftCut; split; exact hn.mono subset_union_left; exact hn
lemma lift_ne_all {e f : ℕ} {C : Finset ℕ} (hC : C⊆G.vertices\B) (hn : C≠G.vertices\B) :
    liftCut G B e f C≠G.vertices := by
  have he : ((G.vertices\B)\C).Nonempty := sdiff_nonempty.mpr fun h=>hn (Subset.antisymm hC h)
  obtain ⟨x,hx⟩ := he
  obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
  obtain ⟨hV,hB⟩ := mem_sdiff.mp hx1
  intro h; exact hx2 ((lift_mem_outside G B C hB).mp (h ▸ hV))
theorem outside_connected {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (hEF : G.cut B={e,f}) (hne : e≠f)
    (hB : B⊆G.vertices) (h : G.Connected) : (outsideG G B he hf).Connected := by
  intro C hC hneC hproper
  apply card_pos.mp
  rw [outside_cut_card G B he hf hEF hne hC]
  exact card_pos.mpr (h _ (lift_subset G B hB hC) (lift_nonempty G B hneC) (lift_ne_all G B hC hproper))
theorem outside_even {e f : ℕ} (he : e∈G.cut B) (hf : f∈G.cut B) (hEF : G.cut B={e,f}) (hne : e≠f)
    (hB : B⊆G.vertices) (h : G.EvenCut) : (outsideG G B he hf).EvenCut := by
  intro C hC; rw [outside_cut_card G B he hf hEF hne hC]; exact h _ (lift_subset G B hB hC)

end
end MS
