import GlobalPairs
noncomputable section
open Set
namespace BL
variable {m : ℕ} (hm : 2≤m)
def Outside (t : ℝ) : Prop := ∀ j f w, w∉Set.range (inCap hm j) → form j f t (pos hm t w)<0
lemma listed_facet (t : ℝ) (ht : 0<t) (out : Outside hm t) (i : FIdx m) : EFacet (pos hm t) (listedSet hm i) := by
  cases i with
  | inl s => exact lid_facet hm s t
  | inr jf => exact cap_facet hm t ht out jf.1 jf.2
lemma geometric_listed_edge (t : ℝ) (ht : 0<t) (out : Outside hm t) (i : FIdx m) (v w : V m)
    (h : listedEdge hm i v w) : EEdge (pos hm t) v w := by
  obtain ⟨hne,j,hj⟩ := listed_pair hm i v w h
  have E := exposed_inter (listed_facet hm t ht out i).2.1 (listed_facet hm t ht out j).2.1
  rw [hj] at E; exact ⟨hne,E⟩
def localIncident (f : LocalF) (u v : LocalV) : Prop := (u,v)∈localEdges f ∨ (v,u)∈localEdges f
set_option maxHeartbeats 1000000 in
lemma local_degree (f : LocalF) : ∀ u∈localFace f, ∃ v w : LocalV, v≠w ∧ localIncident f u v ∧ localIncident f u w := by
  simp only [localIncident]
  cases f
  case va i => fin_cases i <;> decide
  case av i => fin_cases i <;> decide
  case ab i => fin_cases i <;> decide
  case top => decide
lemma listed_degree (i : FIdx m) (v : V m) (hv : v∈listedSet hm i) :
    ∃ w x : V m, w≠x ∧ listedEdge hm i v w ∧ listedEdge hm i v x := by
  cases i with
  | inl s =>
    obtain ⟨j,rfl⟩ := hv
    refine ⟨.old (cycle hm j) s,.old ((cycle hm).symm j) s,?_ ,⟨j,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    · intro he; have H := (Vertex.old.inj he).1; exact cycle_two_ne hm j (by rw [H]; simp)
    · exact ⟨(cycle hm).symm j,Or.inr ⟨by simp,rfl⟩⟩
  | inr jf =>
    rcases jf with ⟨j,f⟩
    obtain ⟨u,hu,rfl⟩ := hv
    obtain ⟨v,w,hne,hv,hw⟩ := local_degree f u hu
    refine ⟨inCap hm j v,inCap hm j w,fun he=>hne (inCap_inj hm j he),?_ ,?_⟩
    · rcases hv with h|h
      · exact ⟨(u,v),h,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨(v,u),h,Or.inr ⟨rfl,rfl⟩⟩
    · rcases hw with h|h
      · exact ⟨(u,w),h,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨(w,u),h,Or.inr ⟨rfl,rfl⟩⟩
lemma edge_in_listed (t : ℝ) (ht : 0<t) (out : Outside hm t) (P : PolyFacts (pos hm t))
    (i : FIdx m) (v w : V m) (e : EEdge (pos hm t) v w) (hv : v∈listedSet hm i) (hw : w∈listedSet hm i) :
    listedEdge hm i v w := by
  obtain ⟨a,b,hn,ha,hb⟩ := listed_degree hm i v hv
  have ha' := geometric_listed_edge hm t ht out i v a ha
  have hb' := geometric_listed_edge hm t ht out i v b hb
  have ham := (listed_edge_members hm i v a ha).2
  have hbm := (listed_edge_members hm i v b hb).2
  rcases P.polygon_degree _ (listed_facet hm t ht out i) v a b w hv ham hbm hw ha' hb' e hn with rfl|rfl
  · exact ha
  · exact hb
abbrev Facets (p : V m→Space) := {S : Set (V m) // EFacet p S}
def inc (p : V m→Space) (S : Facets p) (e : V m×V m) : Prop := EEdge p e.1 e.2 ∧ e.1∈S.val ∧ e.2∈S.val
lemma complete_facet_list (t : ℝ) (ht : 0<t) (out : Outside hm t) (P : PolyFacts (pos hm t)) :
    Function.Surjective (fun i : FIdx m => (⟨listedSet hm i,listed_facet hm t ht out i⟩ : Facets (pos hm t))) := by
  let face (i : FIdx m) : Facets (pos hm t) := ⟨listedSet hm i,listed_facet hm t ht out i⟩
  have Hcon (S : Facets (pos hm t)) : Relation.ReflTransGen (shares (inc (pos hm t))) (face (.inl true)) S := by
    induction P.connected (face (.inl true)) S with
    | refl => exact .refl
    | @tail x y hxy h ih =>
      obtain ⟨v,w,e,hx,hx',hy,hy'⟩ := h
      exact ih.tail ⟨(v,w),⟨e,hx,hx'⟩,⟨e,hy,hy'⟩⟩
  have Htwo (S T U : Facets (pos hm t)) (e : V m×V m) (hS : inc _ S e) (hT : inc _ T e) (hU : inc _ U e) (hne : S≠T) : U=S ∨ U=T := by
    have H := P.two S.val T.val U.val S.property T.property U.property (fun e=>hne (Subtype.ext e)) e.1 e.2 hS.1 hS.2.1 hS.2.2 hT.2.1 hT.2.2 hU.2.1 hU.2.2
    exact H.imp Subtype.ext Subtype.ext
  have Hmate (i : FIdx m) (e : V m×V m) (h : inc _ (face i) e) : ∃ j, face i≠face j ∧ inc _ (face j) e := by
    have he := edge_in_listed hm t ht out P i e.1 e.2 h.1 h.2.1 h.2.2
    obtain ⟨_,j,hp⟩ := listed_pair hm i e.1 e.2 he
    refine ⟨j,?_ ,?_⟩
    · intro eq; have eq' : listedSet hm i=listedSet hm j := congrArg Subtype.val eq
      have H : listedSet hm i={e.1,e.2} := by rw [←hp,←eq',inter_self]
      exact NC_not_pair (listed_facet hm t ht out i).2.2 e.1 e.2 H
    · have h1 : e.1∈({e.1,e.2}:Set (V m)) := by simp
      have h2 : e.2∈({e.1,e.2}:Set (V m)) := by simp
      rw [←hp] at h1 h2
      exact ⟨h.1,h1.2,h2.2⟩
  exact exhaust (inc (pos hm t)) face (.inl true) Hcon Htwo Hmate
lemma actual_edge_iff (t : ℝ) (ht : 0<t) (out : Outside hm t) (P : PolyFacts (pos hm t)) (v w : V m) :
    EEdge (pos hm t) v w ↔ ∃ i : FIdx m, listedEdge hm i v w := by
  constructor
  · intro h
    obtain ⟨S,hs,hv,hw⟩ := P.covered v w h
    obtain ⟨i,hi⟩ := complete_facet_list hm t ht out P ⟨S,hs⟩
    have he : listedSet hm i=S := congrArg Subtype.val hi
    exact ⟨i,edge_in_listed hm t ht out P i v w h (he.symm▸hv) (he.symm▸hw)⟩
  · rintro ⟨i,h⟩; exact geometric_listed_edge hm t ht out i v w h
end BL
