import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Convex.Basic
namespace BM
open Set MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

abbrev End (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

def refIso (u:V) : V ≃ₗᵢ[ℝ] V := (ℝ ∙ u)ᗮ.reflection
def R (u:V) : End V := (refIso u).toContinuousLinearMap

theorem R_apply (u x:V) (hu:‖u‖=1) :
    R u x = x - (2 * ⟪u,x⟫) • u := by
  change (ℝ ∙ u)ᗮ.reflection x = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [hu]
  rw [two_smul,←add_smul]
  congr 1
  ring

theorem R_isometry (u:V) (x:V) : ‖R u x‖=‖x‖ := (refIso u).norm_map x

theorem R_sq (u x:V) : R u (R u x)=x :=
  (ℝ ∙ u)ᗮ.reflection_reflection x

def planeReflect (u:V) (a:ℝ) (x:V) : V := R u x+(2*a)•u

theorem planeReflect_formula (u x:V) (a:ℝ) (hu:‖u‖=1) :
    planeReflect u a x=x+(2*(a-⟪u,x⟫))•u := by
  rw [planeReflect,R_apply u x hu]
  rw [mul_sub,sub_smul]
  abel

theorem inner_unit (u:V) (hu:‖u‖=1) : ⟪u,u⟫=1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num

theorem planeReflect_coord (u x:V) (a:ℝ) (hu:‖u‖=1) :
    ⟪u,planeReflect u a x⟫=2*a-⟪u,x⟫ := by
  rw [planeReflect_formula u x a hu,inner_add_right,real_inner_smul_right,inner_unit u hu]
  ring

theorem planeReflect_sq (u x:V) (a:ℝ) (hu:‖u‖=1) :
    planeReflect u a (planeReflect u a x)=x := by
  rw [planeReflect_formula u _ a hu,planeReflect_coord u x a hu,planeReflect_formula u x a hu,add_assoc,←add_smul]
  have h:2*(a-⟪u,x⟫)+2*(a-(2*a-⟪u,x⟫))=0:=by ring
  simp [h]

theorem planeReflect_fixed {u x:V} {a:ℝ} (hu:‖u‖=1) (hx:⟪u,x⟫=a) :
    planeReflect u a x=x := by simp [planeReflect_formula u x a hu,hx]

theorem planeReflect_cont (u:V) (a:ℝ) : Continuous (planeReflect u a) :=
  (R u).continuous.add continuous_const

theorem planeReflect_cont_a (u x:V) : Continuous (fun a:ℝ=>planeReflect u a x) := by
  unfold planeReflect
  fun_prop

theorem planeReflect_dist (u x:V) (a:ℝ) (hu:‖u‖=1) :
    ‖planeReflect u a x-x‖=2*|a-⟪u,x⟫| := by
  rw [planeReflect_formula u x a hu,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]

def cap (K:Set V) (u:V) (a:ℝ) : Set V := {x∈K|a≤⟪u,x⟫}
def folds (K:Set V) (u:V) (a:ℝ) : Prop := planeReflect u a '' cap K u a ⊆K
def allowed (K:Set V) (u:V) : Set ℝ := {a|folds K u a}
def threshold (K:Set V) (u:V) : ℝ := sInf (allowed K u)

def clamped (u x:V) (a:ℝ) : V := x-(2*max (⟪u,x⟫-a) 0)•u

theorem folds_iff_clamped (K:Set V) (u:V) (a:ℝ) (hu:‖u‖=1) :
    folds K u a ↔∀x∈K,clamped u x a∈K := by
  constructor
  · intro h x hx
    by_cases ha:a≤⟪u,x⟫
    · have he:clamped u x a=planeReflect u a x:=by
        rw [clamped,max_eq_left (sub_nonneg.mpr ha),planeReflect_formula u x a hu,sub_eq_add_neg,←neg_smul]
        congr 1 <;> ring
      rw [he]
      exact h (mem_image_of_mem _ ⟨hx,ha⟩)
    · simpa [clamped,max_eq_right (sub_nonpos.mpr (le_of_not_ge ha))] using hx
  · intro h y hy
    obtain ⟨x,⟨hx,ha⟩,rfl⟩:=hy
    have he:clamped u x a=planeReflect u a x:=by
      rw [clamped,max_eq_left (sub_nonneg.mpr ha),planeReflect_formula u x a hu,sub_eq_add_neg,←neg_smul]
      congr 1 <;> ring
    rw [←he]
    exact h x hx

theorem allowed_closed (K:Set V) (u:V) (hu:‖u‖=1) (hK:IsClosed K) :
    IsClosed (allowed K u) := by
  have he:allowed K u=⋂ x∈K,(clamped u x) ⁻¹' K:=by
    ext a
    simp [allowed,folds_iff_clamped K u a hu]
  rw [he]
  refine isClosed_iInter fun x=>isClosed_iInter fun hx=>hK.preimage ?_
  unfold clamped
  fun_prop

theorem coord_bounds (K:Set V) (hK:IsCompact K) (u:V) (hu:‖u‖=1) :
    ∃ B:ℝ,0≤B ∧ ∀x∈K, -B≤⟪u,x⟫ ∧ ⟪u,x⟫≤B := by
  obtain ⟨B,hB⟩:=hK.isBounded.exists_norm_le
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x hx
  have h:=abs_real_inner_le_norm u x
  rw [hu,one_mul] at h
  have ha:|⟪u,x⟫|≤max B 0:=h.trans ((hB x hx).trans (le_max_left _ _))
  exact abs_le.mp ha

theorem allowed_nonempty (K:Set V) (hK:IsCompact K) (u:V) (hu:‖u‖=1) :
    (allowed K u).Nonempty := by
  obtain ⟨B,hB,bnd⟩:=coord_bounds K hK u hu
  refine ⟨B+1,?_⟩
  rintro y ⟨x,⟨hx,hx'⟩,rfl⟩
  linarith [(bnd x hx).2]

theorem allowed_bddBelow (K:Set V) (hK:IsCompact K) (hne:K.Nonempty) (u:V) (hu:‖u‖=1) :
    BddBelow (allowed K u) := by
  obtain ⟨B,hB,bnd⟩:=coord_bounds K hK u hu
  obtain ⟨x,hx⟩:=hne
  refine ⟨-B,?_⟩
  intro a ha
  by_contra! h
  have hxcap:x∈cap K u a:=⟨hx,by linarith [(bnd x hx).1]⟩
  have hy:planeReflect u a x∈K:=ha (mem_image_of_mem _ hxcap)
  have hy': -B≤⟪u,planeReflect u a x⟫:=(bnd _ hy).1
  rw [planeReflect_coord u x a hu] at hy'
  linarith [(bnd x hx).1]

theorem threshold_allowed (K:Set V) (hK:IsCompact K) (hne:K.Nonempty) (u:V) (hu:‖u‖=1) :
    folds K u (threshold K u) :=
  (allowed_closed K u hu hK.isClosed).csInf_mem (allowed_nonempty K hK u hu) (allowed_bddBelow K hK hne u hu)

theorem threshold_le (K:Set V) (hK:IsCompact K) (hne:K.Nonempty) (u:V) (hu:‖u‖=1)
    (a:ℝ) (ha:folds K u a) : threshold K u≤a :=
  csInf_le (allowed_bddBelow K hK hne u hu) ha

end
end BM
