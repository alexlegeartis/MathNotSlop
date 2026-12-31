import Homeo
import Incidence
namespace Nandakumar
noncomputable section
open Set Metric Function
open scoped ENNReal NNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
def coordLin (p q : P) : P →ₗ[ℝ] P where
  toFun x := x.1 • p+x.2 • q
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

/-- An actual affine formula on each entire closed triangle, including shared edges. -/
lemma gridMap_affine (d : V→P) (t : Tri) :
    ∃ B : P→ₗ[ℝ]P,∃ b : P,∀ x∈Cell t,gridMap d x=B x+b := by
  rcases t with ⟨a,b⟩
  let p (v : V) := gp v+d v
  cases b
  · let p0 := p a
    let p1 := p (a+e1)
    let p2 := p (a+e2)
    refine ⟨coordLin (p1-p0) (p2-p0), p0-(a.1:ℝ) • (p1-p0)-(a.2:ℝ) • (p2-p0),?_⟩
    intro x hx
    have H := cell_hats_lower hx
    rw [gridMap_bary d hx,show vertexSet (a,false)={a,a+e1,a+e2} by simp [vertexSet],
      sum_three _ (corner_ne1 a) (corner_ne2 a) (corner_ne12 a),H.1,H.2.1,H.2.2.1]
    change (1-(x.1-(a.1:ℝ))-(x.2-(a.2:ℝ))) • p0+
      (x.1-(a.1:ℝ)) • p1+(x.2-(a.2:ℝ)) • p2 = _
    apply Prod.ext <;> simp [coordLin] <;> ring
  · let p0 := p (a+e1+e2)
    let p1 := p (a+e1)
    let p2 := p (a+e2)
    refine ⟨coordLin (p0-p2) (p0-p1),
      p0+((a.2:ℝ)+1) • (p1-p0)+((a.1:ℝ)+1) • (p2-p0),?_⟩
    intro x hx
    have H := cell_hats_upper hx
    rw [gridMap_bary d hx,show vertexSet (a,true)={a+e1+e2,a+e1,a+e2} by simp [vertexSet],
      sum_three _ (corner_top_ne1 a) (corner_top_ne2 a) (corner_ne12 a),H.2.2.2,H.2.1,H.2.2.1]
    change ((x.1-(a.1:ℝ))+(x.2-(a.2:ℝ))-1) • p0+
      (1-(x.2-(a.2:ℝ))) • p1+(1-(x.1-(a.1:ℝ))) • p2 = _
    apply Prod.ext <;> simp [coordLin] <;> ring

def baseTile (L : ℝ) (t : Tri) := Hull (base L) (vertexSet t)
def newTile {L ε : ℝ} (A : VertexAssignment L ε) (t : Tri) := Hull A.f (vertexSet t)

lemma linear_image_hull (B : P→ₗ[ℝ]P) (p : V→P) (s : Finset V) :
    B '' Hull p s = Hull (fun v=>B (p v)) s := by
  ext y
  constructor
  · rintro ⟨x,⟨w,hw,hs,rfl⟩,rfl⟩
    exact ⟨w,hw,hs,by simp [map_sum]⟩
  · rintro ⟨w,hw,hs,rfl⟩
    exact ⟨_,⟨w,hw,hs,rfl⟩,by simp [map_sum]⟩
lemma baseTile_image (L : ℝ) (hL : 0<L) (t : Tri) :
    (liftHomeo L hL) '' Cell t=baseTile L t := by
  rw [cell_eq_hull]
  exact linear_image_hull (liftL L) gp (vertexSet t)

lemma mapGridPhysical_face {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) {t : Tri} {s : Finset V} (hst : s⊆vertexSet t) :
    mapGridPhysical A hL hε hs '' Hull gp s=Hull A.f s := by
  have H := gridMap_face_image (delta A) hst
  have H1 : mapGridPhysical A hL hε hs '' Hull gp s =
      liftL L '' (gridMap (delta A) '' Hull gp s) := by rw [image_image]; rfl
  rw [H1,H, linear_image_hull]
  simp only [delta_vertex A hL]

lemma perturb_face {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) {t : Tri} {s : Finset V} (hst : s⊆vertexSet t) :
    perturbHomeo A hL hε hs '' Hull (base L) s=Hull A.f s := by
  change perturbHomeo A hL hε hs '' Hull (fun v=>liftL L (gp v)) s = _
  rw [←linear_image_hull (liftL L) gp s]
  rw [image_image]
  have H : (fun x=>perturbHomeo A hL hε hs (liftL L x))= mapGridPhysical A hL hε hs := by
    funext x
    simp [perturbHomeo_apply,unlift_lift L hL]
  rw [H]
  exact mapGridPhysical_face A hL hε hs hst

lemma perturb_affine {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) (t : Tri) :
    ∃ B : P→ₗ[ℝ]P,∃ b : P,∀ x∈baseTile L t,perturbHomeo A hL hε hs x=B x+b := by
  obtain ⟨B,b,h⟩ := gridMap_affine (delta A) t
  refine ⟨(liftL L).comp (B.comp (unliftL L)), liftL L b,?_⟩
  intro x hx
  rw [←baseTile_image L hL t] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  simp only [liftHomeo_apply,perturbHomeo_apply,unlift_lift L hL,LinearMap.comp_apply]
  rw [h z hz,map_add]

/-- These consequences of a homeomorphic image of the grid provide the actual global arrangement.
The input hulls may be proper faces as well as triangles. -/
structure Arrangement (p : V→P) : Prop where
  three : ∀ t,(vertexSet t).card=3
  nondegenerate : ∀ t a b c, a∈vertexSet t→b∈vertexSet t→c∈vertexSet t→
      a≠b→a≠c→b≠c→noncol (p a) (p b) (p c)
  cover : (⋃ t : Tri, Hull p (vertexSet t))=univ
  meet : ∀ t s, Hull p (vertexSet t) ∩ Hull p (vertexSet s)=Hull p (vertexSet t∩vertexSet s)
  propermeet : ∀ {t s : Tri}, t≠s→(vertexSet t∩vertexSet s).card≤2
  localFinite : ∀ x : P, ∃ U : Set P, IsOpen U ∧ x∈U ∧ {t : Tri | (Hull p (vertexSet t)∩U).Nonempty}.Finite
  edges : ∀ u v, u≠v→(Adj u v ↔ ∃ t : Tri,u∈vertexSet t ∧ v∈vertexSet t)
  edgeTwo : ∀ {u v : V}, Adj u v→ ∃ t s : Tri,t≠s ∧ {q : Tri | u∈vertexSet q ∧ v∈vertexSet q}={t,s}

lemma arrangement_of_homeo (p : V→P) (T : P ≃ₜ P)
    (hface : ∀ (t : Tri) (s : Finset V), s⊆vertexSet t→T '' Hull gp s=Hull p s)
    (hnc : ∀ t a b c, a∈vertexSet t→b∈vertexSet t→c∈vertexSet t→
      a≠b→a≠c→b≠c→noncol (p a) (p b) (p c)) : Arrangement p := by
  have hT (t : Tri) : T '' Cell t=Hull p (vertexSet t) := by rw [cell_eq_hull]; exact hface t _ (Finset.Subset.rfl)
  refine ⟨vertices_card,hnc,?_,?_,@common_face_card,?_,?_,@each_edge_two⟩
  · ext x
    constructor
    · simp
    · intro _
      let z := T.symm x
      have hz := chosen_mem z
      apply mem_iUnion.mpr
      refine ⟨chosenCell z,?_⟩
      rw [←hT]
      exact ⟨z,hz,T.apply_symm_apply x⟩
  · intro t s
    rw [←hT t,←hT s,←image_inter T.injective,cell_inter]
    exact hface t _ Finset.inter_subset_left
  · intro x
    let z := T.symm x
    let U := T '' ball z 1
    have hU : IsOpen U := T.isOpenMap _ isOpen_ball
    have hx : x∈U := ⟨z,mem_ball_self (by norm_num),T.apply_symm_apply x⟩
    refine ⟨U,hU,hx,(cell_locally_finite z).subset ?_⟩
    intro t ht
    obtain ⟨y,hy,h'y⟩ := ht
    rw [←hT] at hy
    obtain ⟨w,hw,rfl⟩ := hy
    obtain ⟨w',hw',he⟩ := h'y
    have he' : w'=w := T.injective he
    exact ⟨w,hw,he' ▸ hw'⟩
  · intro u v hne
    constructor
    · intro h
      obtain ⟨t,s,hts,he⟩ := each_edge_two h
      have H : t∈{q : Tri | u∈vertexSet q ∧ v∈vertexSet q} := by rw [he]; simp
      exact ⟨t,H⟩
    · rintro ⟨t,hu,hv⟩
      exact vertex_adj hu hv hne

lemma base_nondeg (L : ℝ) (hL : 0<L) (t : Tri) (a b c : V)
    (ha : a∈vertexSet t) (hb : b∈vertexSet t) (hc : c∈vertexSet t)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) : noncol (base L a) (base L b) (base L c) := by
  have H1 := base_edge (vertex_adj ha hb hab) L hL
  have H2 := base_edge (vertex_adj ha hc hac) L hL
  have H3 := base_edge (vertex_adj hb hc hbc) L hL
  have E1 := elen_sq (base L a) (base L b)
  have E2 := elen_sq (base L a) (base L c)
  have E3 := elen_sq (base L b) (base L c)
  rw [H1] at E1; rw [H2] at E2; rw [H3] at E3
  let u := base L a
  let v := base L b
  let w := base L c
  change L^2=sqDist u v at E1
  change L^2=sqDist u w at E2
  change L^2=sqDist v w at E3
  change noncol u v w
  unfold noncol determinant sqDist at *
  simp only [Prod.fst_sub,Prod.snd_sub]
  intro H
  have ID : ((v.1-u.1)*(w.2-u.2)-(v.2-u.2)*(w.1-u.1))^2 =
      ((u.1-v.1)^2+(u.2-v.2)^2)*((u.1-w.1)^2+(u.2-w.2)^2)-
      (((u.1-v.1)^2+(u.2-v.2)^2+((u.1-w.1)^2+(u.2-w.2)^2)-((v.1-w.1)^2+(v.2-w.2)^2))/2)^2 := by ring
  rw [←E1,←E2,←E3,H] at ID
  have h := pow_pos hL 4
  nlinarith
lemma base_arrangement (L : ℝ) (hL : 0<L) : Arrangement (base L) :=
  arrangement_of_homeo (base L) (liftHomeo L hL)
    (fun _ s _=>linear_image_hull (liftL L) gp s) (base_nondeg L hL)
lemma assigned_arrangement {L ε : ℝ} (A : VertexAssignment L ε) (hL : 0<L) (hε : 0<ε)
    (hs : 12*(4/L*ε)<1) : Arrangement A.f :=
  arrangement_of_homeo A.f (mapGridPhysical A hL hε hs)
    (fun _ _ hst=>mapGridPhysical_face A hL hε hs hst) (fun _ a b c _ _ _=>A.noncollinear a b c)

end
end Nandakumar
#print axioms Nandakumar.perturb_affine
#print axioms Nandakumar.base_arrangement
#print axioms Nandakumar.assigned_arrangement
