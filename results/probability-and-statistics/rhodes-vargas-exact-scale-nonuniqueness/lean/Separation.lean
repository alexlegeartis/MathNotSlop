import Base
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity

open MeasureTheory Set
open scoped ENNReal
namespace RV
noncomputable section

def Carried (μ:Measure ℝ) : Prop :=
  ∃ S : Set ℝ, MeasurableSet S ∧ volume S=0 ∧ μ Sᶜ=0
def Full (μ:Measure ℝ) : Prop := ∀ a b:ℝ, a<b → 0<μ (Ioo a b)
def rotate (q:O) (μ:Measure Plane) : Measure Plane := μ.map (act q)
def localized (q:O) (μ:Measure Plane) : Measure Plane := (rotate q μ).restrict B

lemma affine_null {S:Set ℝ} (hS:MeasurableSet S) (h0:volume S=0)
    (a b:ℝ) (hb:b≠0) : volume ((fun y:ℝ=>a+b*y) ⁻¹' S)=0 := by
  have hm:Measurable (fun y:ℝ=>b*y):=by fun_prop
  have ht:Measurable (fun y:ℝ=>a+y):=by fun_prop
  have h:=Real.map_volume_mul_left hb
  have H : (volume.map (fun y:ℝ=>a+b*y)) =
      (ENNReal.ofReal |b⁻¹|) • volume := by
    change volume.map ((fun y:ℝ=>a+y) ∘ (fun y:ℝ=>b*y)) = _
    rw [← Measure.map_map ht hm,h,Measure.map_smul]
    congr 1
    exact (measurePreserving_add_left (volume:Measure ℝ) a).map_eq
  change volume (((fun y:ℝ=>a+y) ∘ (fun y:ℝ=>b*y)) ⁻¹' S)=0
  rw [← Measure.map_apply (ht.comp hm) hS]
  change volume.map (fun y:ℝ=>a+b*y) S=0
  rw [H,Measure.smul_apply,h0,smul_zero]

lemma skew_null (μ:Measure ℝ) [SFinite μ] {S:Set ℝ} (hS:MeasurableSet S)
    (h0:volume S=0) (a b:ℝ) (hb:b≠0) :
    (μ.prod volume) ((fun x:Plane=>a*x.1+b*x.2) ⁻¹' S)=0 := by
  have hm:Measurable (fun x:Plane=>a*x.1+b*x.2):=by fun_prop
  rw [Measure.prod_apply (hm hS)]
  have he: ∀ x:ℝ, volume (Prod.mk x ⁻¹' ((fun p:Plane=>a*p.1+b*p.2) ⁻¹' S))=0 := by
    intro x; exact affine_null hS h0 (a*x) b hb
  simp [he]

lemma prod_pos (μ ν:Measure ℝ) [SFinite ν] (hμ:Full μ) (hν:Full ν) :
    0 < (μ.prod ν) B := by
  apply lt_of_lt_of_le _ (measure_mono inner_subset)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (ne_of_gt (hμ _ _ (by norm_num))) (ne_of_gt (hν _ _ (by norm_num)))

lemma local_univ (q:O) (μ:Measure Plane) :
    localized q μ univ=μ B := by
  rw [localized,Measure.restrict_apply MeasurableSet.univ,univ_inter,rotate,
    Measure.map_apply (act_meas q) B_meas,act_preimage_B]

lemma coefficients (q r:O) (x:Plane) :
    act (trans r) (act q x) =
      scale x.1 (act (trans r) (act q (1,0))) +
      scale x.2 (act (trans r) (act q (0,1))) := by
  have h : x=scale x.1 (1,0)+scale x.2 (0,1) := by
    ext <;> simp [scale]
  conv_lhs => rw [h]
  rw [act_add,act_add,act_scale,act_scale,act_scale,act_scale]

lemma second_coeff (q r:O) :
    let b:=act (trans r) (act q (0,1))
    b.1≠0 ∨ b.2≠0 := by
  dsimp
  by_contra! h
  have hh:=act_sq (trans r) (act q (0,1))
  rw [act_sq q (0,1)] at hh
  unfold sq at hh
  rw [h.1,h.2] at hh
  norm_num at hh

def coord (j:Bool) (x:Plane) : ℝ := if j then x.2 else x.1
lemma coord_meas (j:Bool) : Measurable (coord j) := by
  cases j
  · have H:coord false = (Prod.fst : Plane→ℝ) := by funext x; simp [coord]
    rw [H]; exact measurable_fst
  · have H:coord true = (Prod.snd : Plane→ℝ) := by funext x; simp [coord]
    rw [H]; exact measurable_snd
lemma coord_coeff (q r:O) (j:Bool) (x:Plane) :
    coord j (act (trans r) (act q x)) =
      coord j (act (trans r) (act q (1,0)))*x.1 +
      coord j (act (trans r) (act q (0,1)))*x.2 := by
  rw [coefficients]
  cases j <;> simp [coord,scale] <;> ring

lemma coord_nonzero (q r:O) :
    ∃ j:Bool, coord j (act (trans r) (act q (0,1)))≠0 := by
  rcases second_coeff q r with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

lemma product_coord_null (ν η:Measure ℝ) [SFinite ν] [SFinite η] (j:Bool)
    {S:Set ℝ} (_hS:MeasurableSet S)
    (hν:j=false→ν Sᶜ=0) (hη:j=true→η Sᶜ=0) :
    (ν.prod η) ((coord j ⁻¹' S)ᶜ)=0 := by
  cases j
  · have H : (coord false ⁻¹' S)ᶜ=Sᶜ ×ˢ (univ:Set ℝ) := by
      ext x; simp [coord]
    rw [H,Measure.prod_prod,hν rfl,zero_mul]
  · have H : (coord true ⁻¹' S)ᶜ=(univ:Set ℝ) ×ˢ Sᶜ := by
      ext x; simp [coord]
    rw [H,Measure.prod_prod,hη rfl,mul_zero]

/-- Deterministic novel discriminator: every rotated product with a Lebesgue
factor vanishes on one of the two null-coordinate carriers of the other
rotated product. This is stronger than the original localized-translation test. -/
theorem separated (μ ν η:Measure ℝ)
    [SFinite μ] [SFinite ν] [SFinite η]
    (hν:Carried ν) (hη:Carried η) (fν:Full ν) (fη:Full η)
    (q r:O) (c d:ℝ≥0∞) (hd:d≠0) :
    c • localized q (μ.prod volume) ≠ d • localized r (ν.prod η) := by
  intro heq
  obtain ⟨j,hb⟩:=coord_nonzero q r
  have hs : ∃ S:Set ℝ, MeasurableSet S ∧ volume S=0 ∧
        (j=false→ν Sᶜ=0) ∧ (j=true→η Sᶜ=0) := by
    cases j
    · obtain ⟨S,hs,h0,hc⟩:=hν
      exact ⟨S,hs,h0,fun _=>hc,by simp⟩
    · obtain ⟨S,hs,h0,hc⟩:=hη
      exact ⟨S,hs,h0,by simp,fun _=>hc⟩
  obtain ⟨S,hS,h0,h1,h2⟩:=hs
  let E := (coord j ∘ act (trans r)) ⁻¹' S
  have hE:MeasurableSet E:=((coord_meas j).comp (act_meas (trans r))) hS
  have left0 : rotate q (μ.prod volume) E=0 := by
    rw [rotate,Measure.map_apply (act_meas q) hE]
    have H : act q ⁻¹' E =
        (fun x:Plane=>coord j (act (trans r) (act q (1,0)))*x.1+
          coord j (act (trans r) (act q (0,1)))*x.2) ⁻¹' S := by
      ext x
      simp only [E,mem_preimage,Function.comp_apply]
      rw [coord_coeff q r j x]
    rw [H]
    exact skew_null μ hS h0 _ _ hb
  have right0 : rotate r (ν.prod η) Eᶜ=0 := by
    rw [rotate,Measure.map_apply (act_meas r) hE.compl]
    have H : act r ⁻¹' Eᶜ=(coord j ⁻¹' S)ᶜ := by
      ext x
      simp [E,Function.comp_apply,trans_act]
    rw [H]
    exact product_coord_null ν η j hS h1 h2
  have lzero:localized q (μ.prod volume) E=0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (s:=B)) E |>.trans_eq left0)
  have rzero:localized r (ν.prod η) Eᶜ=0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (s:=B)) Eᶜ |>.trans_eq right0)
  have H := congrArg (fun m:Measure Plane=>m E) heq
  rw [Measure.smul_apply,Measure.smul_apply,lzero,smul_eq_mul,smul_eq_mul,mul_zero,zero_eq_mul] at H
  have hEr:localized r (ν.prod η) E=0 := H.resolve_left hd
  have huniv : localized r (ν.prod η) univ=0 := by
    rw [← union_compl_self E,measure_union disjoint_compl_right hE.compl,hEr,rzero,zero_add]
  rw [local_univ] at huniv
  exact (ne_of_gt (prod_pos ν η fν fη)) huniv

end
end RV
