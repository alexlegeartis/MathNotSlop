import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Topology.Algebra.Algebra
open Set Filter Complex
noncomputable section
namespace Stroethoff
def D : Set ℂ := Metric.ball 0 1
abbrev Disk := ↥D
lemma D_open : IsOpen D := Metric.isOpen_ball
lemma D_zero : (0:ℂ) ∈ D := by simp [D]
lemma mem_D (z:ℂ) : z∈D ↔ ‖z‖<1 := by simp [D,Metric.mem_ball,dist_zero_right]
def dzero : Disk := ⟨0,D_zero⟩
def restrictF (f:ℂ→ℂ) : Disk→ℂ := fun z=>f z.val
noncomputable def extendF (f:Disk→ℂ) (z:ℂ) : ℂ := by
  classical
  exact if h:z∈D then f ⟨z,h⟩ else 0
@[simp] lemma extend_in (f:Disk→ℂ) (z:Disk) : extendF f z.val=f z := by simp [extendF,z.property]
lemma extend_eq (f:ℂ→ℂ) : EqOn (extendF (restrictF f)) f D := by
  intro z hz; simp [extendF,hz,restrictF]
def BoundedD (f:Disk→ℂ) : Prop := ∃ C:ℝ, ∀ z, ‖f z‖≤C
def HolBound (f:Disk→ℂ) : Prop := AnalyticOnNhd ℂ (extendF f) D ∧ BoundedD f
noncomputable def hinfA : Subalgebra ℂ (Disk→ℂ) where
  carrier := {f | HolBound f}
  add_mem' := by
    intro f g hf hg
    refine ⟨(hf.1.add hg.1).congr D_open ?_,?_⟩
    · intro z hz; simp [extendF,hz,Pi.add_apply]
    · obtain ⟨C,hC⟩ := hf.2
      obtain ⟨E,hE⟩ := hg.2
      exact ⟨C+E,fun z=> (norm_add_le _ _).trans (add_le_add (hC z) (hE z))⟩
  mul_mem' := by
    intro f g hf hg
    refine ⟨(hf.1.mul hg.1).congr D_open ?_,?_⟩
    · intro z hz; simp [extendF,hz,Pi.mul_apply]
    · obtain ⟨C,hC⟩ := hf.2
      obtain ⟨E,hE⟩ := hg.2
      have hC0 := (norm_nonneg _).trans (hC dzero)
      exact ⟨C*E,fun z=>by
        change ‖f z*g z‖≤C*E
        rw [norm_mul]
        exact mul_le_mul (hC z) (hE z) (norm_nonneg _) hC0⟩
  algebraMap_mem' := by
    intro c
    refine ⟨(analyticOnNhd_const (v:=c)).congr D_open ?_, ‖c‖,?_⟩
    · intro z hz; simp [extendF,hz]
    · intro z; simp
abbrev HInf := ↥hinfA
def hv (f:HInf) (z:Disk) : ℂ := f.val z
noncomputable def hfExt (f:HInf) : ℂ→ℂ := extendF f.val
lemma hf_analytic (f:HInf) : AnalyticOnNhd ℂ (hfExt f) D := f.property.1
lemma hf_bounded (f:HInf) : BoundedD f.val := f.property.2
@[simp] lemma hfExt_disk (f:HInf) (z:Disk) : hfExt f z.val=hv f z := extend_in _ _
noncomputable def fromAnalytic (f:ℂ→ℂ) (ha:AnalyticOnNhd ℂ f D) (hb:∃ C:ℝ,∀ z∈D, ‖f z‖≤C) : HInf :=
  ⟨restrictF f, (analyticOnNhd_congr D_open (extend_eq f)).2 ha, by
    obtain ⟨C,hC⟩:=hb; exact ⟨C,fun z=>hC _ z.property⟩⟩
@[simp] lemma fromAnalytic_val (f:ℂ→ℂ) (ha) (hb) (z:Disk) : hv (fromAnalytic f ha hb) z=f z.val := rfl
noncomputable def Z : HInf := fromAnalytic id analyticOnNhd_id (⟨1,fun z hz=>(mem_D z).mp hz |>.le⟩)
@[simp] lemma Z_val (z:Disk) : hv Z z=z.val := rfl
abbrev M := HInf →ₐ[ℂ] ℂ
noncomputable def ev (z:Disk) : M := (Pi.evalAlgHom ℂ (fun _ : Disk=>ℂ) z).comp hinfA.val
@[simp] lemma ev_apply (z:Disk) (f:HInf) : ev z f=hv f z := rfl
instance : TopologicalSpace M := TopologicalSpace.induced (fun m:M=>fun f:HInf=>m f) inferInstance
lemma char_cont (f:HInf) : Continuous (fun m:M=>m f) :=
  (continuous_apply f).comp continuous_induced_dom
lemma ev_inj : Function.Injective ev := by
  intro a b h; apply Subtype.ext; exact congrArg (fun m:M=>m Z) h
end Stroethoff
