import Base
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WinterW

/-- Actual nested Cartesian Euclidean spaces: R^3 × I^k. -/
abbrev Space : ℕ→Type
  | 0=>V3
  | k+1=>Space k×ℝ

instance spaceNorm (k:ℕ):NormedAddCommGroup (Space k):=by
  induction k with
  | zero=>change NormedAddCommGroup V3;infer_instance
  | succ k ih=>
    letI := ih
    change NormedAddCommGroup (Space k×ℝ)
    infer_instance

instance spaceNormed (k:ℕ):NormedSpace ℝ (Space k):=by
  induction k with
  | zero=>change NormedSpace ℝ V3;infer_instance
  | succ k ih=>
    letI := ih
    change NormedSpace ℝ (Space k×ℝ)
    infer_instance

instance spaceMeasure (k:ℕ):MeasureSpace (Space k):=by
  induction k with
  | zero=>change MeasureSpace V3;infer_instance
  | succ k ih=>
    letI := ih
    change MeasureSpace (Space k×ℝ)
    infer_instance

instance spaceBorel (k:ℕ):BorelSpace (Space k):=by
  induction k with
  | zero=>change BorelSpace V3;infer_instance
  | succ k ih=>
    letI := ih
    change BorelSpace (Space k×ℝ)
    infer_instance

instance spaceFinite (k:ℕ):FiniteDimensional ℝ (Space k):=by
  induction k with
  | zero=>change FiniteDimensional ℝ V3;infer_instance
  | succ k ih=>
    letI := ih
    change FiniteDimensional ℝ (Space k×ℝ)
    infer_instance

theorem dimension (k:ℕ):Module.finrank ℝ (Space k)=3+k:=by
  induction k with
  | zero=>change Module.finrank ℝ V3=3;norm_num [Module.finrank_prod]
  | succ k ih=>
    change Module.finrank ℝ (Space k×ℝ)=3+(k+1)
    rw [Module.finrank_prod,ih,Module.finrank_self]
    omega

abbrev Idx : ℕ→Type
  | 0=>Lab
  | k+1=>Idx k×Bool

instance idxFintype (k:ℕ):Fintype (Idx k):=by
  induction k with
  | zero=>change Fintype Lab;infer_instance
  | succ k ih=>
    letI:=ih
    change Fintype (Idx k×Bool)
    infer_instance

instance idxNonempty (k:ℕ):Nonempty (Idx k):=by
  induction k with
  | zero=>change Nonempty Lab;infer_instance
  | succ k ih=>
    letI:=ih
    change Nonempty (Idx k×Bool)
    infer_instance

def pK : (k:ℕ)→Idx k→Space k
  | 0=>p
  | k+1=>vprod (pK k)

def qK : (k:ℕ)→Idx k→Space k
  | 0=>q
  | k+1=>vprod (qK k)

def xK : (k:ℕ)→ℝ→Space k
  | 0=>axis
  | k+1=>fun y=>(xK k y,0)

def tK : (k:ℕ)→ℝ→Space k
  | 0=>target
  | k+1=>fun h=>(tK k h,0)

def evalK : (k:ℕ)→ℝ→Idx k→(Space k)→ₗ[ℝ]ℝ
  | 0=>baseEval
  | k+1=>fun y=>prodEval (evalK k y) 0

/-- Coordinate dot product in the actual Euclidean product and its
linear functional in the second argument. -/
def dotK : (k:ℕ)→Space k→(Space k)→ₗ[ℝ]ℝ
  | 0=>dot3Lin
  | k+1=>fun v=> {
      toFun := fun u=>dotK k v.1 u.1+v.2*u.2
      map_add' := by
        intro u w
        change dotK k v.1 (u.1+w.1)+v.2*(u.2+w.2)=_
        rw [map_add]
        ring
      map_smul' := by
        intro r u
        change dotK k v.1 (r•u.1)+v.2*(r*u.2)=_
        rw [map_smul,smul_eq_mul]
        simp only [RingHom.id_apply]
        ring }

lemma dotK_succ (k:ℕ)(v u:Space k×ℝ):
    dotK (k+1) v u=dotK k v.1 u.1+v.2*u.2:=rfl

theorem evalK_actual (k:ℕ)(y:ℝ)(i:Idx k):
    evalK k y i=dotK k (pK k i-xK k y):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rcases i with ⟨i,j⟩
    apply LinearMap.ext
    intro v
    rcases v with ⟨u,s⟩
    change evalK k y i u+(sgn j-0)*s=dotK k (pK k i-xK k y) u+(sgn j-0)*s
    rw [ih]

def PK (k:ℕ):Set (Space k):=convexHull ℝ (range (pK k))
def QK (k:ℕ):Set (Space k):=convexHull ℝ (range (qK k))

lemma range_sgn:range sgn={(-1:ℝ),1}:=by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    cases j <;> simp [sgn]
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

lemma hull_sgn:convexHull ℝ (range sgn)=Icc (-1) 1:=by
  rw [range_sgn,convexHull_pair,segment_eq_Icc (by norm_num)]

lemma range_vprod {E I:Type*}(v:I→E):range (vprod v)=range v×ˢrange sgn:=by
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨mem_range_self i,mem_range_self j⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨(i,j),Prod.ext hi hj⟩

lemma PK_prod (k:ℕ):PK (k+1)=PK k×ˢIcc (-1:ℝ) 1:=by
  change convexHull ℝ (range (vprod (pK k)))=_
  rw [range_vprod,convexHull_prod,hull_sgn]
  rfl
lemma QK_prod (k:ℕ):QK (k+1)=QK k×ˢIcc (-1:ℝ) 1:=by
  change convexHull ℝ (range (vprod (qK k)))=_
  rw [range_vprod,convexHull_prod,hull_sgn]
  rfl

theorem xK_interior (k:ℕ){y:ℝ}(hy:y∈Ioo (-hi) hi):xK k y∈interior (PK k):=by
  induction k with
  | zero=>exact axis_interior hy
  | succ k ih=>
    rw [PK_prod]
    change (xK k y,0)∈interior (PK k×ˢIcc (-1:ℝ) 1)
    rw [interior_prod_eq,interior_Icc]
    exact ⟨ih,by constructor <;> norm_num⟩

theorem tK_interior (k:ℕ){h:ℝ}(hh:h∈Ioo (-1) 1):tK k h∈interior (QK k):=by
  induction k with
  | zero=>exact target_interior hh
  | succ k ih=>
    rw [QK_prod]
    change (tK k h,0)∈interior (QK k×ˢIcc (-1:ℝ) 1)
    rw [interior_prod_eq,interior_Icc]
    exact ⟨ih,by constructor <;> norm_num⟩

lemma xK_injective (k:ℕ):Function.Injective (xK k):=by
  induction k with
  | zero=>intro y z h;exact congrArg (fun u:V3=>u.2.1) h
  | succ k ih=>
    intro y z h
    exact ih ((Prod.mk.inj h).1)

lemma evalK_good (k:ℕ){y:ℝ}(hy:y∈Ioo (-hi) hi):GoodEval (evalK k y):=by
  induction k with
  | zero=>exact base_good hy
  | succ k ih=>
    change GoodEval (prodEval (evalK k y) 0)
    exact good_prod _ ih (by constructor <;> norm_num)
lemma evalK_cont (k:ℕ)(y:ℝ)(i:Idx k):Continuous (evalK k y i):=by
  induction k with
  | zero=>exact base_eval_cont y i
  | succ k ih=>
    exact prod_cont (evalK k y) ih 0 i
lemma evalK_facets (k:ℕ){y:ℝ}(hy:y∈Ioo (-hi) hi)(i:Idx k):(EvalFacet (evalK k y) i).Nonempty:=by
  induction k with
  | zero=>exact base_facets hy i
  | succ k ih=>
    rcases i with ⟨i,j⟩
    exact prod_facet_nonempty (evalK k y) 0 i j (ih i)

/-- The external standard pyramid formula on each actual Lebesgue
coordinate space. Every application below uses the proved dimension
3+k; not a new predicate about Wachspress or these polytopes. -/
def AllPyramidLaws:Prop:=∀ k:ℕ,PyramidProductLaw (Space k) (3+k)

theorem iter_total_pos (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)(prods:AllPyramidLaws)
    (k:ℕ){y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):0<etotal (evalK k y):=by
  induction k with
  | zero=>exact base_total_pos area pyr lin hy hy1
  | succ k ih=>
    change 0<etotal (prodEval (evalK k y) 0)
    exact product_total_pos _ (evalK_cont k y) (evalK_good k hy) (prods k)
      (by constructor <;> norm_num) (evalK_facets k hy) ih

/-- Actual normalized dual-cone-volume map at constructed interior
points of each full-dimensional higher-dimensional Cartesian product. -/
def wachK (k:ℕ)(y:ℝ):Space k:=eMap (evalK k y) (qK k)

theorem iter_map (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)(prods:AllPyramidLaws)
    (k:ℕ){y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    wachK k y=tK k (z y):=by
  induction k with
  | zero=>
    change wach3 (axis y)=target (z y)
    exact wach_axis area pyr lin hy hy1
  | succ k ih=>
    change eMap (prodEval (evalK k y) 0) (vprod (qK k))=(tK k (z y),0)
    rw [product_map _ _ (evalK_cont k y) (evalK_good k hy) (prods k)
      (by constructor <;> norm_num) (evalK_facets k hy) (iter_total_pos area pyr lin prods k hy hy1)]
    change (wachK k y,0)=_
    rw [ih]

/-- Every dimension d≥3, with the three interior distinct preimages
constructed in the corresponding Cartesian product. -/
theorem all_dimensions_three (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)(prods:AllPyramidLaws)
    (k:ℕ):
    Module.finrank ℝ (Space k)=3+k ∧
    ∃ a b c:ℝ,
      xK k a∈interior (PK k) ∧ xK k b∈interior (PK k) ∧ xK k c∈interior (PK k) ∧
      xK k a≠xK k b ∧ xK k a≠xK k c ∧ xK k b≠xK k c ∧
      tK k (1/16)∈interior (QK k) ∧ wachK k a=tK k (1/16) ∧
      wachK k b=tK k (1/16) ∧ wachK k c=tK k (1/16):=by
  refine ⟨dimension k,?_⟩
  obtain ⟨a,b,c,ha,hb,hc,haz,hbz,hcz⟩:=three_axis_levels
  have A:a∈Icc (-1:ℝ) 1:=⟨ha.1.le,by linarith [ha.2]⟩
  have B:b∈Icc (-1:ℝ) 1:=⟨by linarith [hb.1],by linarith [hb.2]⟩
  have C:c∈Icc (-1:ℝ) 1:=⟨by linarith [hc.1],hc.2.le⟩
  have H:∀ y:ℝ,y∈Icc (-1) 1→y∈Ioo (-hi) hi:=by
    intro y hy
    exact ⟨by linarith [hi_gt,hy.1],by linarith [hi_gt,hy.2]⟩
  refine ⟨a,b,c,xK_interior k (H a A),xK_interior k (H b B),xK_interior k (H c C),?_,?_,?_,
    tK_interior k (by constructor <;> norm_num),?_,?_,?_⟩
  · intro h;have hh:=xK_injective k h;linarith [ha.2,hb.1]
  · intro h;have hh:=xK_injective k h;linarith [ha.2,hc.1]
  · intro h;have hh:=xK_injective k h;linarith [hb.2,hc.1]
  · rw [iter_map area pyr lin prods k (H a A) A,haz]
  · rw [iter_map area pyr lin prods k (H b B) B,hbz]
  · rw [iter_map area pyr lin prods k (H c C) C,hcz]

#print axioms dimension
#print axioms evalK_actual
#print axioms PK_prod
#print axioms iter_map
#print axioms all_dimensions_three
end WinterW
