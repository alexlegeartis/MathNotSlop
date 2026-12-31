import Base
open Set Function
namespace Tabor
noncomputable section

abbrev Interval (a b : ℝ) := Set.Icc a b

/-- The exact dimension-one case of Tabor–Tabor (2009), Theorem 1,
printed p.31: any closed wedge containing the original generators is full. -/
def OneDimTheorem : Prop :=
  ∀ (a b : ℝ),a<b→∀ (g : C(Interval a b,ℝ)),¬ConvFun g→∀ (η : ℝ),0<η→
  ∀ F : Set C(Interval a b,ℝ), ClosedCone F→
  (∀ f,ConvFun f→f∈F)→
  (∀ d : C(Interval a b,Interval a b), SegAffine d→
    (∀ x y,dist (d x) (d y)≤η*dist x y)→g.comp d∈F)→F=univ

def leftEnd {a b : ℝ} (hab : a≤b) : Interval a b := ⟨a,le_rfl,hab⟩
def rightEnd {a b : ℝ} (hab : a≤b) : Interval a b := ⟨b,hab,le_rfl⟩

theorem param_bounds {a b : ℝ} (hab : a<b) (x : Interval a b) :
  0≤(x.val-a)/(b-a) ∧ (x.val-a)/(b-a)≤1 := by
  exact ⟨div_nonneg (sub_nonneg.mpr x.property.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (by linarith [x.property.2])⟩

theorem param_identity {a b : ℝ} (hab : a<b) (x : Interval a b) :
  x.val=(1-(x.val-a)/(b-a))*a+((x.val-a)/(b-a))*b := by
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  <;> ring

/-- A segment-affine map on a nondegenerate interval is the restriction
of an affine real function, with slope bounded by its Lipschitz bound. -/
theorem affine_interval {a b η : ℝ} (hab : a<b)
    (d : C(Interval a b,Interval a b)) (hd : SegAffine d)
    (hlip : ∀ x y,dist (d x) (d y)≤η*dist x y) :
    ∃ c s : ℝ, (∀ x,(d x).val=c+s*x.val) ∧ |s|≤η := by
  let p:=leftEnd hab.le
  let q:=rightEnd hab.le
  let s:=((d q).val-(d p).val)/(b-a)
  let c:=(d p).val-s*a
  refine ⟨c,s,?_,?_⟩
  · intro x
    have H:=param_bounds hab x
    have J:=hd p q ((x.val-a)/(b-a)) H.1 H.2 x (by
      simpa [p,q,leftEnd,rightEnd,smul_eq_mul] using param_identity hab x)
    change (d x).val=(1-(x.val-a)/(b-a))*(d p).val+((x.val-a)/(b-a))*(d q).val at J
    rw [J]
    dsimp [c,s]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    <;> ring
  · have H:=hlip q p
    change dist (d q).val (d p).val≤η*dist b a at H
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hab)] at H
    dsimp [s]
    rw [abs_div,abs_of_pos (sub_pos.mpr hab)]
    exact (div_le_iff₀ (sub_pos.mpr hab)).mpr H

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def segmentEval (a b : ℝ) (u v : E) (x : ℝ) : E :=
  u+((x-a)/(b-a))•(v-u)

theorem segmentEval_eq (a b : ℝ) (u v : E) (x : ℝ) :
  segmentEval a b u v x=(1-(x-a)/(b-a))•u+((x-a)/(b-a))•v := by
  unfold segmentEval
  module

def segmentMap {W : Set E} (hW : Convex ℝ W) (u v : W) {a b : ℝ} (hab : a<b) :
    C(Interval a b,W) :=
  ⟨fun x=>⟨segmentEval a b u.val v.val x.val,by
      rw [segmentEval_eq]
      have H:=param_bounds hab x
      exact hW u.property v.property (by linarith [H.2]) H.1 (by ring)⟩,
    (by
      apply Continuous.subtype_mk
      unfold segmentEval
      fun_prop)⟩

theorem segmentMap_left {W : Set E} (hW : Convex ℝ W) (u v : W)
    {a b : ℝ} (hab : a<b) : segmentMap hW u v hab (leftEnd hab.le)=u := by
  apply Subtype.ext
  change segmentEval a b u.val v.val a=u.val
  simp [segmentEval]

theorem segmentMap_right {W : Set E} (hW : Convex ℝ W) (u v : W)
    {a b : ℝ} (hab : a<b) : segmentMap hW u v hab (rightEnd hab.le)=v := by
  apply Subtype.ext
  change segmentEval a b u.val v.val b=v.val
  simp [segmentEval,ne_of_gt (sub_pos.mpr hab)]

theorem segmentMap_nonconvex {W : Set E} (hW : Convex ℝ W) (h : C(W,ℝ))
    (u v z : W) (t : ℝ) (ht : 0≤t) (ht1 : t≤1)
    (hz : z.val=(1-t)•u.val+t•v.val)
    (hv : (1-t)*h u+t*h v<h z) {a b : ℝ} (hab : a<b) :
    ¬ConvFun (h.comp (segmentMap hW u v hab)) := by
  let x : Interval a b := ⟨(1-t)*a+t*b,by
    constructor <;> nlinarith [mul_nonneg ht (sub_nonneg.mpr hab.le),
       mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hab.le)]⟩
  have he : segmentMap hW u v hab x=z := by
    apply Subtype.ext
    change segmentEval a b u.val v.val ((1-t)*a+t*b)=z.val
    rw [segmentEval_eq,hz]
    have heq : (((1-t)*a+t*b)-a)/(b-a)=t := by
      apply (div_eq_iff (ne_of_gt (sub_pos.mpr hab))).mpr
      ring
    rw [heq]
  intro H
  have J:=H (leftEnd hab.le) (rightEnd hab.le) t ht ht1 x (by rfl)
  change h (segmentMap hW u v hab x)≤(1-t)*h (segmentMap hW u v hab (leftEnd hab.le))+
    t*h (segmentMap hW u v hab (rightEnd hab.le)) at J
  rw [he,segmentMap_left,segmentMap_right] at J
  exact (not_lt_of_ge J) hv

end
end Tabor
