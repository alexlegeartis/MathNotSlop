import Base
import Quotient
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
open Set Filter Topology Complex
noncomputable section
namespace Stroethoff
def CoronaInput : Prop := DenseRange ev
lemma char_bound (C:CoronaInput) (f:HInf) (R:ℝ) (h:∀ z:Disk, ‖hv f z‖≤R) (m:M) :
    ‖m f‖≤R := by
  let S : Set M := {m|‖m f‖≤R}
  have hc : IsClosed S := isClosed_le (continuous_norm.comp (char_cont f)) continuous_const
  have hs : range ev ⊆ S := by rintro _ ⟨z,rfl⟩; exact h z
  exact closure_minimal hs hc (C m)
lemma Z_bound (C:CoronaInput) (m:M) : ‖m Z‖≤1 :=
  char_bound C Z 1 (fun z=>(mem_D z.val).mp z.property |>.le) m
lemma coord_interior (m:M) (h: m Z∈D) : m=ev ⟨m Z,h⟩ := by
  let lam : Disk := ⟨m Z,h⟩
  apply AlgHom.ext
  intro f
  obtain ⟨B,hB⟩ := hf_bounded f
  have hb : ∀ z∈D, ‖hfExt f z‖≤B := fun z hz=>by
    simpa [hfExt,extendF,hz,hv] using hB ⟨z,hz⟩
  obtain ⟨Q,hQ,hQB,hQeq⟩ := bounded_quotient D_open h (hf_analytic f) hb
  let q := fromAnalytic Q hQ hQB
  let c : HInf := algebraMap ℂ HInf (hv f lam)
  let d : HInf := algebraMap ℂ HInf (m Z)
  have he : (Z-d)*q=f-c := by
    apply Subtype.ext
    funext z
    have H := hQeq z.val z.property
    change (z.val-m Z)*Q z.val=hv f z-hv f lam
    simpa [hfExt,extendF,z.property,h,lam,hv] using H
  have H := congrArg (fun g:HInf=>m g) he
  simp [c,d,map_mul,map_sub] at H
  exact sub_eq_zero.mp H.symm
def Corona (m:M) : Prop := m ∉ range ev
lemma corona_unit (C:CoronaInput) {m:M} (h:Corona m) : ‖m Z‖=1 := by
  apply le_antisymm (Z_bound C m)
  by_contra! hh
  exact h ⟨⟨m Z,(mem_D _).2 hh⟩,(coord_interior m ((mem_D _).2 hh)).symm⟩
lemma unit_corona {m:M} (h:‖m Z‖=1) : Corona m := by
  rintro ⟨z,rfl⟩
  have hz:‖z.val‖<1 := (mem_D _).1 z.property
  exact hz.ne (by simpa using h)
lemma char_limit_value (C:CoronaInput) (f:HInf) {F:ℂ→ℂ} (hF:∀ z:Disk,hv f z=F z.val)
    {m:M} (hc:ContinuousAt F (m Z)) : m f=F (m Z) := by
  let l := comap ev (𝓝 m)
  have hl : l.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨x,hxt,⟨z,rfl⟩⟩ := mem_closure_iff_nhds.mp (C m) t ht
    exact ⟨z,hxt⟩
  have he : Tendsto ev l (𝓝 m) := tendsto_iff_comap.mpr le_rfl
  have h1 : Tendsto (fun z:Disk=>z.val) l (𝓝 (m Z)) := by
    simpa [Function.comp_def] using (char_cont Z).continuousAt.tendsto.comp he
  have h2 : Tendsto (fun z:Disk=>hv f z) l (𝓝 (m f)) := by
    simpa [Function.comp_def] using (char_cont f).continuousAt.tendsto.comp he
  letI : l.NeBot := hl
  have h3 := hc.tendsto.comp h1
  apply tendsto_nhds_unique h2
  exact h3.congr (fun z=>(hF z).symm)
end Stroethoff
