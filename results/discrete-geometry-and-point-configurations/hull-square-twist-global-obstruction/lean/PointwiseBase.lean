import OverlapTopology

namespace SquareTwist

open Set Filter
open scoped Topology

/-- The isometric geometric part of a prospective source folding, without
any facewise order assumptions. -/
structure SourceGeometry where
  maps : Face→Affine
  rigid : ∀ u,Rigid (maps u)
  agree_a : ∀ e u v, Adj e u v → (maps u).eval (rp (crease e).full.edge.a)=(maps v).eval (rp (crease e).full.edge.a)
  agree_b : ∀ e u v, Adj e u v → (maps u).eval (rp (crease e).full.edge.b)=(maps v).eval (rp (crease e).full.edge.b)
  opposite : ∀ e u v, Adj e u v → (maps v).det= -(maps u).det

lemma SourceGeometry.agree_open (F : SourceGeometry) {e u v} (h : Adj e u v) {p : P} (hp : edgeOpen (crease e).full.edge p) :
    (F.maps u).eval p=(F.maps v).eval p := by
  obtain ⟨t,_,_,rfl⟩ := hp
  rw [Affine.eval_mix,Affine.eval_mix,F.agree_a e u v h,F.agree_b e u v h]

lemma SourceGeometry.step (F : SourceGeometry) {e u v} (h : Adj e u v) (r : Affine) (hr : Rigid r)
    (ha : r.eval (rp (crease e).full.edge.a)=rp (crease e).full.edge.a)
    (hb : r.eval (rp (crease e).full.edge.b)=rp (crease e).full.edge.b) (hd : r.det= -1) :
    ∀ p : P, (F.maps v).eval p=(F.maps u).eval (r.eval p) :=
  forced_reflection (F.rigid u) (F.rigid v) hr (crease_end_ne e)
    (F.agree_a e u v h) (F.agree_b e u v h) (F.opposite e u v h) ha hb hd

/-- The same forced five maps follow even before defining any facewise order. -/
theorem geometry_forced_table (F : SourceGeometry) {f : Face} (hf : IsFive f) (p : P) :
    (F.maps f).eval p=(F.maps A).eval ((tableMap f).eval p) := by
  have hB (x : P) : (F.maps B).eval x=(F.maps A).eval (mapB.eval x) := by
    rw [mapB_eq]; exact F.step adjAB reflAB rigid_reflAB reflAB_fix_a reflAB_fix_b det_reflAB x
  have hR (x : P) : (F.maps R).eval x=(F.maps A).eval (mapR.eval x) := by
    rw [mapR_eq,←hB]; exact F.step adjBR reflBR rigid_reflBR reflBR_fix_a reflBR_fix_b det_reflBR x
  have hD (x : P) : (F.maps D).eval x=(F.maps A).eval (mapD.eval x) := by
    rw [mapD_eq,←hR]; exact F.step adjRD reflRD rigid_reflRD reflRD_fix_a reflRD_fix_b det_reflRD x
  have hC (x : P) : (F.maps C).eval x=(F.maps A).eval (mapC.eval x) := by
    rw [mapC_eq,←hD]; exact F.step adjDC reflDC rigid_reflDC reflDC_fix_a reflDC_fix_b det_reflDC x
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · rw [table_A,Affine.eval_id]
  · rw [table_B]; exact hB p
  · rw [table_R]; exact hR p
  · rw [table_D]; exact hD p
  · rw [table_C]; exact hC p

lemma geometry_strict_incidence (F : SourceGeometry) (i : Fin 6) :
    CreaseMeetsOpen F.maps (inc i).e (inc i).u (inc i).third := by
  refine ⟨(F.maps A).eval (rp (inc i).foldedPoint),⟨rp (inc i).creasePoint,inc_strict_crease i,?_⟩,
    ⟨rp (inc i).thirdPoint,inc_third_inside i,?_⟩⟩
  · rw [geometry_forced_table F (inc_five i).1,(inc_maps i).1]
  · rw [geometry_forced_table F (inc_five i).2.2,(inc_maps i).2]

lemma geometry_triple_overlap (F : SourceGeometry) (i : Fin 6) :
    TripleOverlap F.maps (inc i).u (inc i).v (inc i).third := by
  refine ⟨(F.maps A).eval (inc i).nearPoint,
    ⟨(inc i).nearU,(near_inside i).1,?_⟩,
    ⟨(inc i).nearV,(near_inside i).2.1,?_⟩,
    ⟨(inc i).nearThird,(near_inside i).2.2,?_⟩⟩
  · rw [geometry_forced_table F (inc_five i).1,(near_maps i).1]
  · rw [geometry_forced_table F (inc_five i).2.1,(near_maps i).2.1]
  · rw [geometry_forced_table F (inc_five i).2.2,(near_maps i).2.2]

/-- Actual overlapping original points in two open faces. -/
def PairOK (F : Face→Affine) (u v : Face) (x y : P) : Prop :=
    openQ (faceQuad u) x ∧ openQ (faceQuad v) y ∧ (F u).eval x=(F v).eval y

def PointDomain (F : Face→Affine) (x y : P) : Prop := ∃ u v : Face,u≠v ∧ PairOK F u v x y

lemma PairOK.symm {F u v x y} (h : PairOK F u v x y) : PairOK F v u y x := ⟨h.2.1,h.1,h.2.2.symm⟩
lemma PairOK.mix {F u v x y x' y'} {t : ℝ} (h : PairOK F u v x y) (h' : PairOK F u v x' y') (ht : 0≤t) (ht1 : t≤1) :
    PairOK F u v (mix x x' t) (mix y y' t) := by
  refine ⟨open_mix h.1 h'.1 ht ht1,open_mix h.2.1 h'.2.1 ht ht1,?_⟩
  rw [Affine.eval_mix,Affine.eval_mix,h.2.2,h'.2.2]

lemma overlap_pairOK {F u v} (h : Overlap F u v) : ∃ x y,PairOK F u v x y := by
  obtain ⟨p,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := h
  exact ⟨x,y,hx,hy,hx'.trans hy'.symm⟩

/-- Pointwise formulation of the necessary source conditions, rather than a
facewise order assumption. Values concern only actual overlapping original
noncrease points. The consistency condition here uses just straight paths in
the point-pair domain, a special case of the path-connected condition in
Akitaya–Demaine–Ku §3.1(3). The local taco-tortilla condition reflects §3.1(4b):
a third sheet through a fold cannot be between its two sides sufficiently
near the coincident crease point. M/V compatibility is only required at one
such pair for an assigned adjacent crease; consistency will propagate it. -/
structure PointwiseNecessaryFold extends SourceGeometry where
  layer : P→P→Bool
  antisymm : ∀ x y, PointDomain maps x y → layer x y= !(layer y x)
  line_consistent : ∀ x y x' y', (∀ s ∈ Icc (0:ℝ) 1, PointDomain maps (mix x x' s) (mix y y' s)) → layer x y=layer x' y'
  local_taco : ∀ e u v k, Adj e u v → k≠u → k≠v → ∀ x z : P,
    edgeOpen (crease e).full.edge x → openQ (faceQuad k) z → (maps u).eval x=(maps k).eval z →
    ∃ ε : ℝ, 0<ε ∧ ∀ xu xv zk : P, PairOK maps u k xu zk → PairOK maps v k xv zk →
      dist xu x<ε → dist xv x<ε → dist zk z<ε → layer xu zk=layer xv zk
  mv_exists : ∀ e u v, Adj e u v → Overlap maps u v → ∃ x y, PairOK maps u v x y ∧
    (layer x y=true ↔ (((maps u).det>0) ↔ (crease e).full.mv=MV.M))

/-- Facewise comparison extracted by choosing one point-pair. Choice outside
the overlap is immaterial and never used. -/
noncomputable def PointwiseNecessaryFold.above (F : PointwiseNecessaryFold) (u v : Face) : Bool := by
  classical
  exact if h : ∃ x y, PairOK F.maps u v x y then
    F.layer (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else false

/-- The chosen facewise comparison agrees with *every* actual pointwise pair:
interpolating the two points in each original convex face preserves their
coincidence after folding. Hence the source consistency condition applies. -/
theorem pointwise_above_agrees (F : PointwiseNecessaryFold) {u v : Face} (hne : u≠v) {x y : P}
    (h : PairOK F.maps u v x y) : F.above u v=F.layer x y := by
  classical
  unfold PointwiseNecessaryFold.above
  have hex : ∃ x y,PairOK F.maps u v x y := ⟨x,y,h⟩
  rw [dif_pos hex]
  let x0 := Classical.choose hex
  let y0 := Classical.choose (Classical.choose_spec hex)
  have h0 : PairOK F.maps u v x0 y0 := Classical.choose_spec (Classical.choose_spec hex)
  apply F.line_consistent
  intro s hs
  exact ⟨u,v,hne,PairOK.mix h0 h hs.1 hs.2⟩

lemma pointwise_antisymm (F : PointwiseNecessaryFold) {u v} (hne : u≠v) (h : Overlap F.maps u v) : F.above u v= !(F.above v u) := by
  obtain ⟨x,y,hxy⟩ := overlap_pairOK h
  rw [pointwise_above_agrees F hne hxy,pointwise_above_agrees F hne.symm hxy.symm]
  exact F.antisymm x y ⟨u,v,hne,hxy⟩

lemma pointwise_mv (F : PointwiseNecessaryFold) {e u v} (ha : Adj e u v) (ho : Overlap F.maps u v) :
    F.above u v=true ↔ (((F.maps u).det>0) ↔ (crease e).full.mv=MV.M) := by
  obtain ⟨x,y,hpair,hmv⟩ := F.mv_exists e u v ha ho
  rw [pointwise_above_agrees F ha.1 hpair]; exact hmv

end SquareTwist
