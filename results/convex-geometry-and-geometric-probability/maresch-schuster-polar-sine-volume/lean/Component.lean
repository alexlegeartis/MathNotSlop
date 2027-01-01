import GraphBound
open scoped BigOperators
namespace MS
noncomputable section
open Finset

def restrictG (G : MultiGraph) (B : Finset ℕ) : MultiGraph where
  vertices := B
  edges := innerEdges G B
  src := G.src
  dst := G.dst
  mem_src e he := (mem_filter.mp he).2.1
  mem_dst e he := (mem_filter.mp he).2.2
lemma emptycut_edge {G : MultiGraph} {B : Finset ℕ} (h : G.cut B=∅) {e : ℕ} (he : e∈G.edges) :
    G.src e∈B ↔ G.dst e∈B := by
  by_contra! hne
  have hcut : e∈G.cut B := by apply mem_filter.mpr; tauto
  rw [h] at hcut; exact notMem_empty e hcut
lemma restrict_cut {G : MultiGraph} {B : Finset ℕ} (h : G.cut B=∅) {C : Finset ℕ} (hC : C⊆B) :
    (restrictG G B).cut C=G.cut C := by
  ext e
  change e∈(innerEdges G B).filter _ ↔ e∈G.cut C
  simp only [innerEdges,MultiGraph.cut,mem_filter]
  constructor <;> intro H
  · tauto
  · have hs : G.src e∈C → G.src e∈B := fun hh=>hC hh
    have hd : G.dst e∈C → G.dst e∈B := fun hh=>hC hh
    have he := emptycut_edge h H.1
    tauto
lemma restrict_even {G : MultiGraph} {B : Finset ℕ} (h : G.cut B=∅) (hB : B⊆G.vertices) (he : G.EvenCut) :
    (restrictG G B).EvenCut := by
  intro C hC; rw [restrict_cut h hC]; exact he C (hC.trans hB)
lemma ext_eq_inner_compl {G : MultiGraph} {B : Finset ℕ} : extEdges G B=innerEdges G (G.vertices\B) := by
  ext e
  simp only [extEdges,innerEdges,mem_filter,mem_sdiff]
  constructor <;> intro H
  · exact ⟨H.1,⟨⟨G.mem_src e H.1,H.2.1⟩,⟨G.mem_dst e H.1,H.2.2⟩⟩⟩
  · exact ⟨H.1,H.2.1.2,H.2.2.2⟩
lemma emptycut_partition {G : MultiGraph} {B : Finset ℕ} (hc : G.cut B=∅) :
    (restrictG G B).edges ∪ (restrictG G (G.vertices\B)).edges=G.edges := by
  change innerEdges G B ∪ innerEdges G (G.vertices\B)=G.edges
  rw [←ext_eq_inner_compl,←touch_split G B,←touch_cut_split G B,hc,union_empty]
lemma emptycut_disjoint {G : MultiGraph} {B : Finset ℕ} :
    Disjoint (restrictG G B).edges (restrictG G (G.vertices\B)).edges := by
  change Disjoint (innerEdges G B) (innerEdges G (G.vertices\B))
  rw [←ext_eq_inner_compl]
  exact (touch_disj G B).mono_left (by intro x hx; simp only [innerEdges,touch,mem_filter] at *; tauto)
lemma partition_perm (G : MultiGraph) {B : Finset ℕ} (hB : B⊆G.vertices) :
    G.vertices.toList.Perm (B.toList++(G.vertices\B).toList) := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) _).mpr
  · intro v; simp only [List.mem_append,mem_toList,mem_sdiff]; have hh : v∈B → v∈G.vertices := fun h=>hB h; tauto
  · apply List.nodup_append.mpr
    refine ⟨nodup_toList _,nodup_toList _,?_⟩
    intro x hx y hy he; subst y
    exact (mem_sdiff.mp (mem_toList.mp hy)).2 (mem_toList.mp hx)

variable {S H : Type} [Fintype S] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (F : Frame S H) (K : ℕ→Bilin H)
lemma baseProd_depends (G : MultiGraph) : Depends G.vertices.toList (baseProd F G K) := by
  intro a c h
  unfold baseProd
  apply prod_congr rfl; intro e he
  rw [h _ (mem_toList.mpr (G.mem_src e he)),h _ (mem_toList.mpr (G.mem_dst e he))]
lemma depends_indep {l : List ℕ} {f : Fun S ℕ} (h : Depends l f) {v : ℕ} (hv : v∉l) : Indep v f := by
  intro a s; apply h; intro x hx
  rw [Function.update_of_ne (show x≠v from fun h=>hv (h ▸ hx))]
lemma integrable_indep_const (l : List ℕ) (f : Fun S ℕ) (h : Depends l f) (a : ℕ→S) :
    integrate F.w l f=fun _=>integrate F.w l f a := funext fun a'=>int_depends F.w h a' a
lemma base_prod_partition (G : MultiGraph) {B : Finset ℕ} (h : G.cut B=∅) :
    baseProd F G K=baseProd F (restrictG G B) K*baseProd F (restrictG G (G.vertices\B)) K := by
  funext a
  unfold baseProd
  change (∏ e∈G.edges,(K e).map (F.u (a (G.src e))) (F.u (a (G.dst e)))) =
    (∏ e∈(restrictG G B).edges,(K e).map (F.u (a (G.src e))) (F.u (a (G.dst e)))) *
    (∏ e∈(restrictG G (G.vertices\B)).edges,(K e).map (F.u (a (G.src e))) (F.u (a (G.dst e))))
  rw [←Finset.prod_union (emptycut_disjoint (G:=G) (B:=B)),emptycut_partition h]

theorem disconnected_factor (G : MultiGraph) {B : Finset ℕ} (hB : B⊆G.vertices) (hcut : G.cut B=∅) (a : ℕ→S) :
    integrate F.w G.vertices.toList (baseProd F G K) a=
    integrate F.w B.toList (baseProd F (restrictG G B) K) a *
      integrate F.w (G.vertices\B).toList (baseProd F (restrictG G (G.vertices\B)) K) a := by
  rw [int_perm F.w (partition_perm G hB),integrate_append,base_prod_partition F K G hcut]
  have hD : ∀ v∈B.toList,Indep v (baseProd F (restrictG G (G.vertices\B)) K) := by
    intro v hv; apply depends_indep (baseProd_depends F K _)
    change v∉(G.vertices\B).toList
    rw [mem_toList]
    exact fun h=>(mem_sdiff.mp h).2 (mem_toList.mp hv)
  rw [int_mul_indep F.w _ _ _ hD]
  have he : integrate F.w B.toList (baseProd F (restrictG G B) K) = fun _=>integrate F.w B.toList (baseProd F (restrictG G B) K) a :=
    integrable_indep_const F B.toList (baseProd F (restrictG G B) K) (baseProd_depends F K (restrictG G B)) a
  rw [he]
  have he' : ((fun _=>integrate F.w B.toList (baseProd F (restrictG G B) K) a)*baseProd F (restrictG G (G.vertices\B)) K) =
    fun v=>integrate F.w B.toList (baseProd F (restrictG G B) K) a*baseProd F (restrictG G (G.vertices\B)) K v := rfl
  rw [he',int_mul_const]

end
end MS
