import Certificate
import Flip
import Polygon
import Length
noncomputable section
open Set
open scoped ENNReal
namespace Wichiramala

def PlaneArc : Set Plane := gamma '' Icc 0 1
def PlaneQ : Set Plane := convexHull ℝ (Set.range (fun i:Fin 4=>toPlane (qv i)))

lemma planeArc_image : PlaneArc=toPlane '' ArcPt:=by
  ext z; constructor
  · rintro ⟨t,ht',rfl⟩
    have H:d*t∈Icc 0 d:=⟨mul_nonneg d_pos.le ht'.1,by nlinarith [mul_le_mul_of_nonneg_left ht'.2 d_pos.le]⟩
    exact ⟨curve (d*t),⟨d*t,H,rfl⟩,rfl⟩
  · rintro ⟨w,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨x/d,⟨div_nonneg hx.1 d_pos.le,(div_le_one d_pos).mpr hx.2⟩,?_⟩
    unfold gamma
    rw [mul_div_cancel₀ _ d_pos.ne']

theorem planeArc_polyline : PlaneArc=
    segment ℝ (toPlane (v 0)) (toPlane (v 1)) ∪
    segment ℝ (toPlane (v 1)) (toPlane (v 2)) ∪
    segment ℝ (toPlane (v 2)) (toPlane (v 3)):=by
  rw [planeArc_image,arc_polyline,PolyArc,image_union,image_union]
  change planeLE.toLinearMap.toAffineMap '' segment ℝ (v 0) (v 1) ∪
    planeLE.toLinearMap.toAffineMap '' segment ℝ (v 1) (v 2) ∪
    planeLE.toLinearMap.toAffineMap '' segment ℝ (v 2) (v 3)=_
  simp only [image_segment]
  rfl

lemma planeQ_image : PlaneQ=toPlane '' Q:=by
  change convexHull ℝ (Set.range (toPlane ∘ qv))=planeLE.toLinearMap '' convexHull ℝ (Set.range qv)
  rw [LinearMap.image_convexHull,Set.range_comp]
  rfl

lemma planeQ_cut {z:Plane} (hz:z∈PlaneQ):Cut (fromPlane z):=by
  rw [planeQ_image] at hz
  obtain ⟨w,hw,rfl⟩:=hz
  rw [from_to]
  exact hull_subset_cut hw

lemma vertex_plane_mem (i:Fin 4):toPlane (v i)∈PlaneArc:=by
  rw [planeArc_image]
  exact ⟨v i,vertex_mem i,rfl⟩

-- Convexity in the actual Euclidean space and membership in the frontier
-- of the arc's own convex hull, not merely a turn-sign surrogate.
lemma planeArc_convex_boundary : PlaneArc⊆frontier (convexHull ℝ PlaneArc):=by
  have Hconv:Convex ℝ (toPlane '' Trap):=trap_convex.linear_image planeLE.toLinearMap
  have Hboundary:PlaneArc⊆frontier (toPlane '' Trap):=by
    rw [planeArc_image]
    change planeCLE.toHomeomorph '' ArcPt ⊆ frontier (planeCLE.toHomeomorph '' Trap)
    rw [←planeCLE.toHomeomorph.image_frontier]
    exact image_mono arc_on_boundary
  have Hsub:PlaneArc⊆toPlane '' Trap:=by
    rw [planeArc_image]
    apply image_mono
    rintro z ⟨x,hx,rfl⟩
    exact curve_trap hx
  have Hhull:convexHull ℝ PlaneArc⊆toPlane '' Trap:=convexHull_min Hsub Hconv
  intro z hz
  refine ⟨subset_closure (subset_convexHull ℝ _ hz),?_⟩
  intro hi
  exact (Hboundary hz).2 (interior_mono Hhull hi)

def UnitConvexArc (s:Set Plane):Prop :=
  ∃ γ:ℝ→Plane,ContinuousOn γ (Icc 0 1) ∧ Set.InjOn γ (Icc 0 1) ∧
    eVariationOn γ (Icc 0 1)=1 ∧ s=γ '' Icc 0 1 ∧ s⊆frontier (convexHull ℝ s)

theorem planeArc_unit_convex : UnitConvexArc PlaneArc:=
  ⟨gamma,gamma_cont.continuousOn,gamma_inj.injOn,gamma_length,rfl,planeArc_convex_boundary⟩

-- Every Euclidean isometry is excluded, without assumptions on orientation.
theorem no_euclidean_placement (f:Plane→Plane) (hf:Isometry f):¬f '' PlaneArc⊆PlaneQ:=by
  intro h
  let g:Pt→Pt:=fun z=>fromPlane (f (toPlane z))
  have hg:EucIso g:=plane_isometry f hf
  have hv:∀ i:Fin 4,Cut (g (v i)):=by
    intro i
    exact planeQ_cut (h ⟨toPlane (v i),vertex_plane_mem i,rfl⟩)
  obtain ⟨e,t,he,H⟩:=isometry_normal_form g hg
  rcases H with H|H
  · apply no_fit e t he
    intro i
    rw [←H (v i)]
    exact hv i
  · have Hfit:∀ i:Fin 4,Cut (place e t ((v i).1,-(v i).2)):=by
      intro i; rw [←H (v i)]; exact hv i
    exact no_fit _ _ (flip_unit he) (flip_fits e t Hfit)

theorem segment_lengths :
    dist (toPlane (v 0)) (toPlane (v 1))=7/20 ∧
    dist (toPlane (v 1)) (toPlane (v 2))=3/10 ∧
    dist (toPlane (v 2)) (toPlane (v 3))=7/20:=by
  refine ⟨?_,?_,?_⟩ <;> apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp <;>
    rw [toPlane_dist_sq] <;> norm_num [sqdist,v,Fin.ext_iff]

-- The rational area calculation by triangulation (the determinant formula
-- for the two triangles making up the source quadrilateral).
def triangle_area (x y z:Pt):ℝ := |det (diff y x) (diff z x)|/2
def quadrilateral_area : ℝ := triangle_area (qv 0) (qv 1) (qv 2)+triangle_area (qv 0) (qv 2) (qv 3)
lemma quadrilateral_area_exact : quadrilateral_area=57557/240000:=by
  norm_num [quadrilateral_area,triangle_area,det,diff,qv,a,Fin.ext_iff]
lemma area_clip_formula : quadrilateral_area=1/4-(1/2-a)*(1/2-1/3):=by
  rw [quadrilateral_area_exact]; norm_num [a]

theorem wichiramala_figure311 :
    UnitConvexArc PlaneArc ∧ (∀ f:Plane→Plane,Isometry f→¬f '' PlaneArc⊆PlaneQ):=
  ⟨planeArc_unit_convex,no_euclidean_placement⟩

theorem not_a_universal_cover :
    ¬∀ s:Set Plane,UnitConvexArc s→∃ f:Plane→Plane,Isometry f∧f '' s⊆PlaneQ:=by
  intro h
  obtain ⟨f,hf,hs⟩:=h PlaneArc planeArc_unit_convex
  exact no_euclidean_placement f hf hs

end Wichiramala
