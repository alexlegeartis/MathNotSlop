import MeasurableOps
import Action
import Normalize
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Set
open scoped ENNReal NNReal
namespace RV
noncomputable section

abbrev R1 := RM ℝ
abbrev R2 := RM Plane

def vol1 : R1 := ⟨volume,inferInstance⟩
def vol2 : R2 := ⟨volume,inferInstance⟩
def rotRM (q:O) (m:R2) : R2 := RM.push (linearO q).toHomeomorph m
lemma rot_coe (q:O) (m:R2) : (rotRM q m:Measure Plane)=rotate q m := rfl
def dil1 (r:ℝ) (hr:r≠0) : ℝ≃ₜℝ where
  toFun := fun x=>r*x
  invFun := fun x=>r⁻¹*x
  left_inv := by intro x; field_simp
  right_inv := by intro x; field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def dil2 (r:ℝ) (hr:r≠0) : Plane≃ₜPlane := (dil1 r hr).prodCongr (dil1 r hr)
lemma dil2_apply (r:ℝ) (hr:r≠0) (x:Plane) : dil2 r hr x=scale r x := rfl

def shift1 (a:ℝ) : ℝ≃ₜℝ where
  toFun:=fun x=>a+x
  invFun:=fun x=>x-a
  left_inv:=by intro x; ring
  right_inv:=by intro x; ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop
def shift2 (a:Plane) : Plane≃ₜPlane := (shift1 a.1).prodCongr (shift1 a.2)
lemma shift2_apply (a x:Plane) : shift2 a x=a+x := rfl

def cut1 (m:R1):R1 := m.restrict I
def cut2 (m:R2):R2 := m.restrict B
def zoom1 (l:ℝ) (hl:l≠0) (m:R1):R1 := cut1 (RM.push (dil1 l⁻¹ (inv_ne_zero hl)) m)
def zoom2 (l:ℝ) (hl:l≠0) (m:R2):R2 := cut2 (RM.push (dil2 l⁻¹ (inv_ne_zero hl)) m)
def make (p:R1×R1) (q:O):R2 := rotRM q (RM.prod p.1 p.2)
def makeLocal (p:R1×R1) (q:O):R2 := cut2 (make p q)

/-- Jointly measurable sampling operation of the independent products and rotation. -/
lemma rotRM_meas : Measurable (fun p:O×R2=>rotRM p.1 p.2) :=
  RM.joint_push_meas (fun p:O×R2 => (linearO p.1).toHomeomorph)
    (act_joint.comp (show Measurable (fun z:(O×R2)×Plane=>(z.1.1,z.2)) by fun_prop)) Prod.snd measurable_snd
lemma make_meas : Measurable (fun p:(R1×R1)×O=>make p.1 p.2) :=
  rotRM_meas.comp (measurable_snd.prodMk (RM.prod_meas.comp measurable_fst))
lemma cut1_meas:Measurable cut1:=RM.restrict_meas I I_meas
lemma cut2_meas:Measurable cut2:=RM.restrict_meas B B_meas
lemma makeLocal_meas : Measurable (fun p:(R1×R1)×O=>makeLocal p.1 p.2) :=
  cut2_meas.comp make_meas
lemma zoom1_meas (l:ℝ) (hl:l≠0) : Measurable (zoom1 l hl) :=
  cut1_meas.comp (RM.push_meas _)
lemma zoom2_meas (l:ℝ) (hl:l≠0) : Measurable (zoom2 l hl) :=
  cut2_meas.comp (RM.push_meas _)

lemma push_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z] (e:X≃ₜY) (f:Y≃ₜZ) (μ:RM X) :
    RM.push f (RM.push e μ) = RM.push (e.trans f) μ := by
  apply RM.ext
  exact Measure.map_map f.continuous.measurable e.continuous.measurable

lemma push_prod (f g:ℝ≃ₜℝ) (μ ν:R1) :
    RM.push (f.prodCongr g) (RM.prod μ ν) = RM.prod (RM.push f μ) (RM.push g ν) := by
  apply RM.ext
  exact (Measure.map_prod_map _ _ f.continuous.measurable g.continuous.measurable).symm

lemma cut_rot (q:O) (m:R2) : cut2 (rotRM q m)=rotRM q (cut2 m) := by
  apply RM.ext
  change ((m:Measure Plane).map (act q)).restrict B=((m:Measure Plane).restrict B).map (act q)
  rw [Measure.restrict_map (act_meas q) B_meas,act_preimage_B]

lemma cut_rect (μ ν:R1) : cut2 (RM.prod (cut1 μ) (cut1 ν))=cut2 (RM.prod μ ν) := by
  apply RM.ext
  change (((μ:Measure ℝ).restrict I).prod ((ν:Measure ℝ).restrict I)).restrict B =
    ((μ:Measure ℝ).prod (ν:Measure ℝ)).restrict B
  rw [Measure.prod_restrict,Measure.restrict_restrict_of_subset B_subset]

lemma makeLocal_cut (p:R1×R1) (q:O) :
    makeLocal (cut1 p.1,cut1 p.2) q=makeLocal p q := by
  unfold makeLocal make
  rw [cut_rot,cut_rect,←cut_rot]

lemma zoom_make (l:ℝ) (hl:l≠0) (p:R1×R1) (q:O) :
    zoom2 l hl (make p q)=makeLocal (zoom1 l hl p.1,zoom1 l hl p.2) q := by
  unfold zoom2 makeLocal make
  rw [show RM.push (dil2 l⁻¹ (inv_ne_zero hl)) (rotRM q (RM.prod p.1 p.2)) =
      rotRM q (RM.push (dil2 l⁻¹ (inv_ne_zero hl)) (RM.prod p.1 p.2)) by
    apply RM.ext
    change ((↑(RM.prod p.1 p.2):Measure Plane).map (act q)).map (scale l⁻¹) =
      ((↑(RM.prod p.1 p.2):Measure Plane).map (scale l⁻¹)).map (act q)
    rw [Measure.map_map (scale_meas _) (act_meas _),Measure.map_map (act_meas _) (scale_meas _)]
    congr 1; funext x; exact (act_scale q _ x).symm]
  have H:=push_prod (dil1 l⁻¹ (inv_ne_zero hl)) (dil1 l⁻¹ (inv_ne_zero hl)) p.1 p.2
  change RM.push (dil2 l⁻¹ (inv_ne_zero hl)) (RM.prod p.1 p.2)=_ at H
  rw [H]
  exact (makeLocal_cut (RM.push (dil1 l⁻¹ (inv_ne_zero hl)) p.1,RM.push (dil1 l⁻¹ (inv_ne_zero hl)) p.2) q).symm

lemma rot_comp (q r:O) (m:R2) : rotRM q (rotRM r m)=rotRM (compO q r) m := by
  apply RM.ext
  change ((m:Measure Plane).map (act r)).map (act q)=(m:Measure Plane).map (act (compO q r))
  rw [Measure.map_map (act_meas q) (act_meas r)]
  congr 1; funext x; exact (compO_act q r x).symm

lemma shift_rot (q:O) (a:Plane) (m:R2) :
    RM.push (shift2 a) (rotRM q m) =
      rotRM q (RM.push (shift2 (act (trans q) a)) m) := by
  apply RM.ext
  change ((m:Measure Plane).map (act q)).map (shift2 a) =
    ((m:Measure Plane).map (shift2 (act (trans q) a))).map (act q)
  rw [Measure.map_map (shift2 a).continuous.measurable (act_meas q),
    Measure.map_map (act_meas q) (shift2 _).continuous.measurable]
  congr 1; funext x
  simp only [Function.comp_apply,shift2_apply,act_add,act_trans]

lemma scale_push {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e:X≃ₜY) (c:ℝ≥0) (m:RM X) : RM.push e (RM.smul c m)=RM.smul c (RM.push e m) := by
  apply RM.ext
  exact Measure.map_smul c (m:Measure X) e
lemma smul_cut2 (c:ℝ≥0) (m:R2) : cut2 (RM.smul c m)=RM.smul c (cut2 m) := by
  apply RM.ext
  exact Measure.restrict_smul c (m:Measure Plane) B
lemma smul_prod (c d:ℝ≥0) (μ ν:R1) :
    RM.prod (RM.smul c μ) (RM.smul d ν)=RM.smul (c*d) (RM.prod μ ν) := by
  apply RM.ext
  change (c • (μ:Measure ℝ)).prod (d • (ν:Measure ℝ)) = (c*d) • (μ:Measure ℝ).prod (ν:Measure ℝ)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
lemma makeLocal_smul (c d:ℝ≥0) (μ ν:R1) (q:O) :
    makeLocal (RM.smul c μ,RM.smul d ν) q=RM.smul (c*d) (makeLocal (μ,ν) q) := by
  unfold makeLocal make rotRM
  rw [smul_prod,scale_push,smul_cut2]
lemma zoom_vol (l:ℝ) (hl:0<l) : zoom1 l hl.ne' vol1=RM.smul (Real.toNNReal l) (cut1 vol1) := by
  apply RM.ext
  change ((volume:Measure ℝ).map (fun x:ℝ=>l⁻¹*x)).restrict I =
    Real.toNNReal l • (volume:Measure ℝ).restrict I
  rw [Real.map_volume_mul_left (inv_ne_zero hl.ne'),inv_inv,abs_of_pos hl,Measure.restrict_smul]
  rfl
lemma shift_vol (a:ℝ) : RM.push (shift1 a) vol1=vol1 := by
  apply RM.ext
  exact (measurePreserving_add_left (volume:Measure ℝ) a).map_eq

end
end RV
