import Tiling
namespace Nandakumar
noncomputable section
open Set Metric Function
local instance (p : Prop) : Decidable p := Classical.propDecidable p
lemma vertex_in_hull (p : V→P) {s : Finset V} {v : V} (hv : v∈s) : p v∈Hull p s := by
  let w : V→ℝ := fun u=>if u=v then 1 else 0
  refine ⟨w,?_,?_,?_⟩
  · intro u _
    by_cases h : u=v <;> simp [w,h]
  · simp [w,hv]
  · simp [w,hv]
lemma hull_singleton (p : V→P) (v : V) : Hull p {v}={p v} := by
  ext x
  constructor
  · rintro ⟨w,hw,hs,hx⟩
    simp at hs hx
    simpa [hs] using hx
  · intro hx
    subst x
    exact vertex_in_hull p (by simp)

lemma hull_pair (p : V→P) {u v : V} (h : u≠v) (x : P) :
    x∈Hull p {u,v} ↔ ∃ r : ℝ,0≤r ∧ r≤1 ∧ x=(1-r) • p u+r • p v := by
  constructor
  · rintro ⟨w,hw,hs,hx⟩
    simp [h] at hs hx
    refine ⟨w v,hw v (by simp),?_,?_⟩
    · linarith [hw u (by simp)]
    · rwa [show 1-w v=w u by linarith]
  · rintro ⟨r,h0,h1,hx⟩
    let w : V→ℝ := fun a=>if a=u then 1-r else r
    refine ⟨w,?_,?_,?_⟩
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp [w,h,Ne.symm h,h0,sub_nonneg.mpr h1]
    · simp [w,h,Ne.symm h]
    · simpa [w,h,Ne.symm h] using hx
lemma small_hull_noInterior (p : V→P) (hp : Injective p) (s : Finset V) (hs : s.card≤2) :
    interior (Hull p s)=∅ := by
  by_cases h : s.card≤1
  · obtain ⟨v,hv⟩ := Finset.card_le_one_iff_subset_singleton.mp h
    have H := interior_mono (Hull_mono (p:=p) hv)
    rw [hull_singleton] at H
    have HD := (point_good (p v)).2.interior_compl
    have HH : ({q : P | q≠p v} : Set P)ᶜ = {p v} := by ext q; simp
    rw [HH] at HD
    rw [HD] at H
    exact le_antisymm H (empty_subset _)
  · have H2 : s.card=2 := by omega
    obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp H2
    have HD := (line_good (fun he=>huv (hp he))).2.interior_compl
    have HH : Hull p {u,v} ⊆ ({q : P | noncol (p u) (p v) q} : Set P)ᶜ := by
      intro x hx
      rcases (hull_pair p huv x).mp hx with ⟨r,hr,hr',rfl⟩
      change ¬ noncol (p u) (p v) ((1-r) • p u+r • p v)
      simp [noncol,determinant]
      ring
    have I := interior_mono HH
    rw [HD] at I
    exact le_antisymm I (empty_subset _)

lemma arrangement_interior_disjoint {p : V→P} (hp : Injective p) (A : Arrangement p)
    {t s : Tri} (hts : t≠s) :
    Disjoint (interior (Hull p (vertexSet t))) (interior (Hull p (vertexSet s))) := by
  rw [Set.disjoint_iff_inter_eq_empty,←interior_inter,A.meet]
  exact small_hull_noInterior p hp _ (A.propermeet hts)

lemma grid_vertex_member (v : V) (t : Tri) : gp v∈Cell t ↔ v∈vertexSet t := by
  constructor
  · intro hv
    by_contra hn
    have H := hat_off_cell hv hn
    have H1 : hat (gp v) v=1 := by simp [hat,h0,gp]
    linarith
  · intro hv
    rw [cell_eq_hull]
    exact vertex_in_hull gp hv

lemma assigned_vertex_member {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) (v : V) (t : Tri) :
    A.f v∈newTile A t ↔ v∈vertexSet t := by
  have H := mapGridPhysical_face A hL hε hs (t:=t) Finset.Subset.rfl
  rw [←cell_eq_hull] at H
  have HV : mapGridPhysical A hL hε hs (gp v)=A.f v := by
    rw [mapGridPhysical_apply,gridMap_vertex,delta_vertex A hL]
  rw [newTile,←H,←HV]
  constructor
  · rintro ⟨x,hx,he⟩
    rw [(mapGridPhysical A hL hε hs).injective he] at hx
    exact (grid_vertex_member v t).mp hx
  · intro h
    exact ⟨gp v,(grid_vertex_member v t).mpr h,rfl⟩
lemma base_vertex_member (L : ℝ) (hL : 0<L) (v : V) (t : Tri) :
    base L v∈baseTile L t ↔ v∈vertexSet t := by
  rw [←baseTile_image L hL t]
  have HV : liftHomeo L hL (gp v)=base L v := rfl
  rw [←HV]
  constructor
  · rintro ⟨x,hx,he⟩
    rw [(liftHomeo L hL).injective he] at hx
    exact (grid_vertex_member v t).mp hx
  · intro h
    exact ⟨gp v,(grid_vertex_member v t).mpr h,rfl⟩

lemma hull_edge_subset_iff (p : V→P)
    (hv : ∀ v t, p v∈Hull p (vertexSet t) ↔ v∈vertexSet t) (u v : V) (t : Tri) :
    Hull p {u,v}⊆Hull p (vertexSet t) ↔ u∈vertexSet t ∧ v∈vertexSet t := by
  constructor
  · intro H
    exact ⟨(hv u t).mp (H (vertex_in_hull p (by simp))), (hv v t).mp (H (vertex_in_hull p (by simp)))⟩
  · rintro ⟨hu,hv'⟩
    apply Hull_mono
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> assumption
lemma geometric_edge_two (p : V→P) (A : Arrangement p)
    (hv : ∀ v t, p v∈Hull p (vertexSet t) ↔ v∈vertexSet t) {u v : V} (h : Adj u v) :
    ∃ t s : Tri,t≠s ∧ {q : Tri | Hull p {u,v}⊆Hull p (vertexSet q)}={t,s} := by
  obtain ⟨t,s,hts,he⟩ := A.edgeTwo h
  refine ⟨t,s,hts,?_⟩
  rwa [show {q : Tri | Hull p {u,v}⊆Hull p (vertexSet q)} =
      {q : Tri | u∈vertexSet q ∧ v∈vertexSet q} by ext q; exact hull_edge_subset_iff p hv u v q]

lemma base_injective (L : ℝ) (hL : 0<L) : Injective (base L) := by
  intro u v he
  have H := (liftHomeo L hL).injective he
  change gp u=gp v at H
  apply Prod.ext
  · have E : (u.1:ℝ)=(v.1:ℝ) := congrArg Prod.fst H
    exact_mod_cast E
  · have E : (u.2:ℝ)=(v.2:ℝ) := congrArg Prod.snd H
    exact_mod_cast E

lemma assigned_distinct_unordered {L ε : ℝ} (A : VertexAssignment L ε) {a b c d : V}
    (h1 : Adj a b) (h2 : Adj c d) (he : elen (A.f a) (A.f b)=elen (A.f c) (A.f d)) :
    (a=c ∧ b=d)∨(a=d ∧ b=c) := by
  rcases before_total (adj_ne h1) with hab|hba <;> rcases before_total (adj_ne h2) with hcd|hdc
  · exact Or.inl (A.distinctEdges a b c d hab hcd h1 h2 he)
  · exact Or.inr (A.distinctEdges a b d c hab hdc h1 (adj_symm h2) (by rwa [elen_symm (A.f d) (A.f c)]))
  · have H := A.distinctEdges b a c d hba hcd (adj_symm h1) h2 (by rwa [elen_symm (A.f b) (A.f a)])
    exact Or.inr ⟨H.2,H.1⟩
  · have H := A.distinctEdges b a d c hba hdc (adj_symm h1) (adj_symm h2)
        (by rwa [elen_symm (A.f b) (A.f a),elen_symm (A.f d) (A.f c)])
    exact Or.inl ⟨H.2,H.1⟩
end
end Nandakumar
#print axioms Nandakumar.arrangement_interior_disjoint
#print axioms Nandakumar.assigned_vertex_member
#print axioms Nandakumar.geometric_edge_two
#print axioms Nandakumar.assigned_distinct_unordered
