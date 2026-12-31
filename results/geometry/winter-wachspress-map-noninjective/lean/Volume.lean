import Parametrize
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WinterW

def vol2 (s:Set V2):ℝ:=(volume s).toReal
def vol3 (s:Set V3):ℝ:=(volume s).toReal

def strip (a b c d:ℝ):Set V2:={v | v.1∈Icc a b ∧ |v.2|≤c+d*v.1}

lemma strip_closed (a b c d:ℝ):IsClosed (strip a b c d):=by
  change IsClosed ({v:V2 | v.1∈Icc a b}∩{v:V2 | |v.2|≤c+d*v.1})
  exact (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le continuous_snd.abs (continuous_const.add (continuous_const.mul continuous_fst)))

/-- Classical affine trapezoid area (equivalently integrating an affine
width over an interval). This external standard geometric theorem is
stated for arbitrary real endpoints and affine widths, not polar cones. -/
def StripAreaLaw:Prop:=
  ∀ a b c d:ℝ,a≤b→(∀ t∈Icc a b,0≤c+d*t)→
    vol2 (strip a b c d)=(b-a)*((c+d*a)+(c+d*b))

/-- The classical pyramid formula for arbitrary measurable planar
bases in actual Lebesgue measure. One can derive by Fubini, using the
cross-section area r² times the base area and integral 1/3. -/
def Pyramid3Law:Prop:=
  ∀ (B:Set V2)(h:ℝ),MeasurableSet B→
    vol3 (pyramid3 B h)=|h|/3*vol2 B

/-- The ordinary invertible linear change-of-variables theorem on
three-dimensional Lebesgue measure, with the explicit determinant
of the matrix whose columns are u,v,w. It applies to arbitrary sets
(as an identity of outer measure, and hence also to measurable sets). -/
def LinearVolume3Law:Prop:=
  ∀ (u v w:V3)(S:Set V3),det3 u v w≠0→
    vol3 (lin3 u v w '' S)=|det3 u v w| *vol3 S

lemma trapA_strip (y:ℝ):trapA y=strip (-M y) (L y) 1 (1+y):=rfl
lemma trapB_strip (y:ℝ):trapB y=strip (-M y) (L y) 1 (-(1-y)):=by
  ext v
  change (_∧|v.2|≤AA y v.1)↔(_∧|v.2|≤1+(-(1-y))*v.1)
  have he:AA y v.1=1+(-(1-y))*v.1:=by unfold AA;ring
  rw [he]

lemma trapA_area (law:StripAreaLaw){y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    vol2 (trapA y)=2*wa y:=by
  rw [trapA_strip,law (-M y) (L y) 1 (1+y) (by linarith [M_pos hy,L_pos hy]) (fun t ht=>(BB_pos hy hy1 ht).le)]
  change (L y- -M y)*(BB y (-M y)+BB y (L y))=_
  rw [BB_M hy,BB_L hy]
  unfold wa
  ring

lemma trapB_area (law:StripAreaLaw){y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    vol2 (trapB y)=2*wb y:=by
  rw [trapB_strip,law (-M y) (L y) 1 (-(1-y)) (by linarith [M_pos hy,L_pos hy]) (fun t ht=>by
    have H:=(AA_pos hy hy1 ht).le
    unfold AA at H
    linarith)]
  have he:1+(-(1-y))*(-M y)=AA y (-M y):=by unfold AA;ring
  have hf:1+(-(1-y))*L y=AA y (L y):=by unfold AA;ring
  rw [he,hf,AA_M hy,AA_L hy]
  unfold wb
  ring

lemma rectangle_strip (y h:ℝ):rectE y h=strip (-AA y h) (AA y h) (BB y h) 0:=by
  ext v
  change (|v.1|≤AA y h∧|v.2|≤BB y h)↔(_∧|v.2|≤BB y h+0*v.1)
  rw [abs_le]
  simp

lemma rect_area (law:StripAreaLaw){y h:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1)(ht:h∈Icc (-M y) (L y)):
    vol2 (rectE y h)=4*AA y h*BB y h:=by
  rw [rectangle_strip,law (-AA y h) (AA y h) (BB y h) 0
    (by linarith [AA_pos hy hy1 ht]) (fun t _=>by simpa using (BB_pos hy hy1 ht).le)]
  ring

lemma cone0_volume (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)
    {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    vol3 (cone3 (axis y) 0)=wa y/3:=by
  rw [cone0 hy hy1]
  change vol3 (lin3 (aBasis y 1) aSecond (aThird 1) '' _)=_
  rw [lin _ _ _ _ (by rw [det_A];norm_num),det_A,pyr _ _ (by rw [trapA_strip];exact (strip_closed _ _ _ _).measurableSet),trapA_area area hy hy1]
  norm_num;ring

lemma cone2_volume (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)
    {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    vol3 (cone3 (axis y) 2)=wa y/3:=by
  rw [cone2 hy hy1]
  change vol3 (lin3 (aBasis y (-1)) aSecond (aThird (-1)) '' _)=_
  rw [lin _ _ _ _ (by rw [det_A];norm_num),det_A,pyr _ _ (by rw [trapA_strip];exact (strip_closed _ _ _ _).measurableSet),trapA_area area hy hy1]
  norm_num;ring

lemma cone1_volume (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)
    {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    vol3 (cone3 (axis y) 1)=wb y/3:=by
  rw [cone1 hy hy1]
  change vol3 (lin3 (bBasis y 1) bSecond (bThird 1) '' _)=_
  rw [lin _ _ _ _ (by rw [det_B];norm_num),det_B,pyr _ _ (by rw [trapB_strip];exact (strip_closed _ _ _ _).measurableSet),trapB_area area hy hy1]
  norm_num;ring

lemma cone3_volume (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)
    {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    vol3 (cone3 (axis y) 3)=wb y/3:=by
  rw [cone3_eq hy hy1]
  change vol3 (lin3 (bBasis y (-1)) bSecond (bThird (-1)) '' _)=_
  rw [lin _ _ _ _ (by rw [det_B];norm_num),det_B,pyr _ _ (by rw [trapB_strip];exact (strip_closed _ _ _ _).measurableSet),trapB_area area hy hy1]
  norm_num;ring

lemma cone4_volume (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)
    {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    vol3 (cone3 (axis y) 4)=we y/3:=by
  rw [cone4 hy]
  change vol3 (lin3 eFirst eSecond eThird '' _)=_
  have ht:L y∈Icc (-M y) (L y):=⟨by linarith [M_pos hy,L_pos hy],le_rfl⟩
  rw [lin _ _ _ _ (by rw [det_E];norm_num),det_E,pyr _ _ (by rw [rectangle_strip];exact (strip_closed _ _ _ _).measurableSet),
    rect_area area hy hy1 ht,abs_of_pos (L_pos hy),AA_L hy,BB_L hy]
  norm_num [we];ring

lemma cone5_volume (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)
    {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    vol3 (cone3 (axis y) 5)=wf y/3:=by
  rw [cone5 hy]
  change vol3 (lin3 eFirst eSecond eThird '' _)=_
  have ht: -M y∈Icc (-M y) (L y):=⟨le_rfl,by linarith [M_pos hy,L_pos hy]⟩
  rw [lin _ _ _ _ (by rw [det_E];norm_num),det_E,pyr _ _ (by rw [rectangle_strip];exact (strip_closed _ _ _ _).measurableSet),
    rect_area area hy hy1 ht,abs_neg,abs_of_pos (M_pos hy),AA_M hy,BB_M hy]
  norm_num [wf];ring

/-- The genuine Wachspress map by normalized volumes of the radial
cones over actual dual facets, not an assumed coordinate formula. -/
def weight3 (x:V3)(i:Lab):ℝ:=vol3 (cone3 x i)
def total3 (x:V3):ℝ:=∑ i:Lab,weight3 x i
def wach3 (x:V3):V3:=∑ i:Lab,(weight3 x i / total3 x)•q i

lemma total_axis (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)
    {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    total3 (axis y)=W y/3:=by
  have h0:=cone0_volume area pyr lin hy hy1
  have h1:=cone1_volume area pyr lin hy hy1
  have h2:=cone2_volume area pyr lin hy hy1
  have h3:=cone3_volume area pyr lin hy hy1
  have h4:=cone4_volume area pyr lin hy hy1
  have h5:=cone5_volume area pyr lin hy hy1
  have hw:∀ i:Lab,weight3 (axis y) i=
      (match i.val with | 0=>wa y/3 | 1=>wb y/3 | 2=>wa y/3 | 3=>wb y/3 | 4=>we y/3 | _=>wf y/3):=by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  unfold total3
  simp_rw [hw]
  simp [Fin.sum_univ_succ,W]
  ring

theorem wach_axis (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law)
    {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    wach3 (axis y)=target (z y):=by
  have h0:=cone0_volume area pyr lin hy hy1
  have h1:=cone1_volume area pyr lin hy hy1
  have h2:=cone2_volume area pyr lin hy hy1
  have h3:=cone3_volume area pyr lin hy hy1
  have h4:=cone4_volume area pyr lin hy hy1
  have h5:=cone5_volume area pyr lin hy hy1
  have hw:∀ i:Lab,weight3 (axis y) i=
      (match i.val with | 0=>wa y/3 | 1=>wb y/3 | 2=>wa y/3 | 3=>wb y/3 | 4=>we y/3 | _=>wf y/3):=by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  have hW:W y≠0:=(W_pos hy).ne'
  unfold wach3
  rw [total_axis area pyr lin hy hy1]
  simp_rw [hw]
  ext <;> simp [Fin.sum_univ_succ,q,target,z] <;> field_simp [hW] <;> ring

/-- Three distinct genuine interior preimages, and an interior image.
The only external inputs are three ordinary geometric volume formulas. -/
theorem actual_three_preimages (area:StripAreaLaw)(pyr:Pyramid3Law)(lin:LinearVolume3Law):
    ∃ a b c:V3,a∈interior P∧b∈interior P∧c∈interior P∧
      a≠b∧a≠c∧b≠c∧target (1/16)∈interior Q∧
      wach3 a=target (1/16)∧wach3 b=target (1/16)∧wach3 c=target (1/16):=by
  obtain ⟨a,b,c,ha,hb,hc,haz,hbz,hcz⟩:=three_axis_levels
  have A:a∈Icc (-1:ℝ) 1:=⟨ha.1.le,by linarith [ha.2]⟩
  have B:b∈Icc (-1:ℝ) 1:=⟨by linarith [hb.1],by linarith [hb.2]⟩
  have C:c∈Icc (-1:ℝ) 1:=⟨by linarith [hc.1],hc.2.le⟩
  have H:∀ y:ℝ,y∈Icc (-1) 1→y∈Ioo (-hi) hi:=by
    intro y hy
    exact ⟨by linarith [hi_gt,hy.1],by linarith [hi_gt,hy.2]⟩
  refine ⟨axis a,axis b,axis c,axis_interior (H a A),axis_interior (H b B),axis_interior (H c C),?_,?_,?_,
    target_interior (by constructor <;> norm_num),?_,?_,?_⟩
  · intro h;have hh:=congrArg (fun v:V3=>v.2.1) h;change a=b at hh;linarith [ha.2,hb.1]
  · intro h;have hh:=congrArg (fun v:V3=>v.2.1) h;change a=c at hh;linarith [ha.2,hc.1]
  · intro h;have hh:=congrArg (fun v:V3=>v.2.1) h;change b=c at hh;linarith [hb.2,hc.1]
  · rw [wach_axis area pyr lin (H a A) A,haz]
  · rw [wach_axis area pyr lin (H b B) B,hbz]
  · rw [wach_axis area pyr lin (H c C) C,hcz]

#print axioms wach_axis
#print axioms actual_three_preimages
end WinterW
