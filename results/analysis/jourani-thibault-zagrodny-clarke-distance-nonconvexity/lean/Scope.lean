import Diagonal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

noncomputable section
namespace JTZ
open Set Filter Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real-analytic hypersurface as a regular analytic scalar level set:
the standard regular-level criterion, with a global defining equation
here. The nonzero derivative is surjective onto ℝ and split. -/
def RegularAnalyticLevel (S : Set H) : Prop :=
  ∃ (g : H→ℝ) (a : ℝ), (∀ x, AnalyticAt ℝ g x) ∧
    S={x | g x=a} ∧ (∀ x∈S,fderiv ℝ g x≠0)

theorem quad_analytic (T : H→L[ℝ] H) (x : H) :
    AnalyticAt ℝ (quad T) x := by
  let B : H→L[ℝ] H→L[ℝ] ℝ := innerSL ℝ
  have hb := B.analyticAt_bilinear (T x,x)
  have hc : AnalyticAt ℝ (fun y : H => (T y,y)) x :=
    (T.analyticAt x).prod
      (show AnalyticAt ℝ (fun y : H=>y) x from (ContinuousLinearMap.id ℝ H).analyticAt x)
  have h := hb.comp (f:=fun y : H => (T y,y)) hc
  change AnalyticAt ℝ (fun y : H=>B (T y) y) x
  exact h

theorem quad_derivative (T : H→L[ℝ] H) (hs : T.IsSymmetric) (x y : H) :
    fderiv ℝ (quad T) x y=2*⟪T x,y⟫ := by
  unfold quad
  have hd : DifferentiableAt ℝ (fun z : H=>z) x := differentiableAt_id
  rw [fderiv_inner_apply ℝ (f:=fun z : H=>T z) (g:=fun z : H=>z) (x:=x) T.differentiableAt hd]
  have hId : fderiv ℝ (fun z : H=>z) x=ContinuousLinearMap.id ℝ H :=
    (hasFDerivAt_id x).fderiv
  rw [hId]
  simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.fderiv]
  have H : ⟪T y,x⟫=⟪T x,y⟫ := by
    rw [real_inner_comm x (T y)]
    exact (hs x y).symm
  rw [H]
  ring

namespace Data
variable (d : Data H)

theorem analytic_hypersurface : RegularAnalyticLevel d.S := by
  refine ⟨quad d.A,1,quad_analytic d.A,rfl,?_⟩
  intro x hx hzero
  have H : fderiv ℝ (quad d.A) x x=2 := by
    rw [quad_derivative d.A d.symm]
    change 2*quad d.A x=2
    rw [show quad d.A x=1 from hx]
    ring
  simp [hzero] at H

/-- The nonzero derivative actually maps onto all scalars (with the
explicit splitting direction x/2 on Q(x)=1). -/
theorem analytic_level_split {x : H} (hx : x∈d.S) (r : ℝ) :
    fderiv ℝ (quad d.A) x ((r/2) • x)=r := by
  rw [quad_derivative d.A d.symm,real_inner_smul_right]
  change 2*(r/2*quad d.A x)=r
  rw [show quad d.A x=1 from hx]
  ring

end Data

section Complete
variable [CompleteSpace H]

/-- The actual Banach dual definition, as in the source p.45. -/
def ClarkeSubdiffDual (f : H→ℝ) (x : H) : Set (StrongDual ℝ H) :=
  {φ | ∀ (v : H) (a : ℝ), UpperSlope f x v a → φ v≤a}

theorem clarke_dual_image (f : H→ℝ) (x : H) :
    ClarkeSubdiffDual f x=(toDual ℝ H) '' ClarkeSubdiff f x := by
  ext φ
  constructor
  · intro hφ
    refine ⟨(toDual ℝ H).symm φ,?_,(toDual ℝ H).apply_symm_apply φ⟩
    intro v a ha
    rw [toDual_symm_apply]
    exact hφ v a ha
  · rintro ⟨g,hg,rfl⟩
    intro v a ha
    rw [toDual_apply_apply]
    exact hg v a ha

theorem clarke_dual_singleton_iff (f : H→ℝ) (x : H) :
    (∃ φ : StrongDual ℝ H, ClarkeSubdiffDual f x={φ}) ↔
      (∃ g : H,ClarkeSubdiff f x={g}) := by
  constructor
  · rintro ⟨φ,hφ⟩
    refine ⟨(toDual ℝ H).symm φ,?_⟩
    rw [clarke_dual_image] at hφ
    ext z
    constructor
    · intro hz
      have hh : toDual ℝ H z∈(toDual ℝ H) '' ClarkeSubdiff f x := ⟨z,hz,rfl⟩
      rw [hφ,mem_singleton_iff] at hh
      exact mem_singleton_iff.mpr ((toDual ℝ H).injective (by simpa using hh))
    · intro hz
      have hφmem : φ∈(toDual ℝ H) '' ClarkeSubdiff f x := by rw [hφ]; simp
      obtain ⟨w,hw,he⟩ := hφmem
      have hw' : w=(toDual ℝ H).symm φ := (toDual ℝ H).injective (by simpa using he)
      rw [mem_singleton_iff] at hz
      rwa [hz,←hw']
  · rintro ⟨g,hg⟩
    exact ⟨toDual ℝ H g,by rw [clarke_dual_image,hg,image_singleton]⟩

/-- Weak sequential convergence in inner products is convergence in the
literal weak topology of the Hilbert space, by Riesz pairing and the
Mathlib weak topology API. -/
theorem weakTends_iff_topology {u : ℕ→H} {x : H} :
    WeakTends u x ↔ Tendsto (fun n=>toWeakSpace ℝ H (u n)) atTop
      (𝓝 (toWeakSpace ℝ H x)) := by
  have hinj : Function.Injective (topDualPairing ℝ H).flip := by
    intro y z h
    have H := congrArg (fun L : (H→L[ℝ]ℝ)→ₗ[ℝ]ℝ => L (toDual ℝ H (y-z))) h
    change ⟪y-z,y⟫=⟪y-z,z⟫ at H
    have H' : ‖y-z‖^2=0 := by
      rw [←real_inner_self_eq_norm_sq,inner_sub_right,H,sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y-z)]))
  have heval : Tendsto (fun n=>toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) ↔
      ∀ φ : StrongDual ℝ H,Tendsto (fun n=>φ (u n)) atTop (𝓝 (φ x)) :=
    WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ H).flip hinj
  rw [heval]
  constructor
  · intro hu φ
    change Tendsto (fun n=>φ (u n)) atTop (𝓝 (φ x))
    simpa [toDual_symm_apply] using hu ((toDual ℝ H).symm φ)
  · intro hu v
    simpa [toDual_apply_apply] using hu (toDual ℝ H v)

theorem weak_nonclosed_of_sequence {S : Set H} {u : ℕ→H} {x : H}
    (hu : ∀ n,u n∈S) (hlim : WeakTends u x) (hx : x∉S) :
    ¬ IsClosed ((toWeakSpace ℝ H) '' S : Set (WeakSpace ℝ H)) := by
  intro hC
  have H := hC.mem_of_tendsto (weakTends_iff_topology.mp hlim)
    (Eventually.of_forall (fun n=>show toWeakSpace ℝ H (u n)∈(toWeakSpace ℝ H) '' S from ⟨u n,hu n,rfl⟩))
  obtain ⟨y,hy,he⟩ := H
  exact hx ((toWeakSpace ℝ H).injective he ▸ hy)

theorem diagonal_not_weakly_closed (wc : WeakCompactness L2) :
    ¬ IsClosed ((toWeakSpace ℝ L2) '' diagonal.S : Set (WeakSpace ℝ L2)) :=
  weak_nonclosed_of_sequence scaledBasis_mem (scaledBasis_weak_zero wc) diagonal.zero_not_S

end Complete

/-- Build the normalized-data structure from exactly the published
operator assumptions on a nonzero Hilbert space, deriving M>0. -/
def ofOperator [Nontrivial H] (A : H→L[ℝ]H) (c M : ℝ)
    (hc : 0<c) (hM : M=‖A‖) (hA : A.IsSymmetric)
    (hl : ∀ x,c*q x≤quad A x) (hu : ∀ x,quad A x≤M*q x) : Data H where
  A := A
  c := c
  M := M
  cpos := hc
  Mpos := by
    rw [hM]
    apply norm_pos_iff.mpr
    intro he
    obtain ⟨x,hx⟩ := exists_ne (0:H)
    have h := hl x
    rw [he] at h
    simp [quad] at h
    have hh : 0<c*q x := mul_pos hc (by unfold q; positivity)
    linarith
  top_norm := hM
  symm := hA
  lower := hl
  upper := hu

/-- Literal general spectral criterion under bounded positive self-adjoint
operator assumptions; dual singleton exactly as posed in the source. -/
theorem published_spectral_criterion [CompleteSpace H] [Nontrivial H]
    (wc : WeakCompactness H) (cs : ClarkeSupport H)
    (A : H→L[ℝ]H) (c M : ℝ) (hc : 0<c) (hM : M=‖A‖) (hA : IsSelfAdjoint A)
    (hl : ∀ x,c*q x≤quad A x) (hu : ∀ x,quad A x≤M*q x) :
    (∀ x : H,∃ φ : StrongDual ℝ H,ClarkeSubdiffDual (distSq {z | quad A z=1}) x={φ}) ↔
      ∀ v : H, A v=M • v → v=0 := by
  let d := ofOperator A c M hc hM (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA) hl hu
  have H := d.spectral_iff wc cs
  constructor
  · intro h
    exact H.mp (fun x=>(clarke_dual_singleton_iff _ _).mp (h x))
  · intro h x
    exact (clarke_dual_singleton_iff _ _).mpr (H.mpr h x)

#print axioms quad_analytic
#print axioms quad_derivative
#print axioms Data.analytic_hypersurface
#print axioms Data.analytic_level_split
#print axioms clarke_dual_image
#print axioms clarke_dual_singleton_iff
#print axioms weakTends_iff_topology
#print axioms weak_nonclosed_of_sequence
#print axioms diagonal_not_weakly_closed
#print axioms published_spectral_criterion
end JTZ
