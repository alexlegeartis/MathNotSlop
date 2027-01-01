import Volume
import Coeff
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Real.Sqrt
open scoped Topology BigOperators
open Set Metric Filter TopologicalSpace
namespace MM
noncomputable section
lemma nonzero_normal {d l} (g : Fin l → V d) (hlt : l < d) :
    ∃ η : V d, unit η ∧ ∀ j, dot η (g j) = 0 := by
  have hn : ¬ Function.Injective (prL g).toLinearMap := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp at hh
    omega
  have hz : ∃ x : V d, (prL g).toLinearMap x = 0 ∧ x ≠ 0 := by
    by_contra h
    apply hn
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx'
    exact h ⟨x,hx,hx'⟩
  obtain ⟨x,hx,hne⟩ := hz
  have hpos := dot_self_pos hne
  let r := Real.sqrt (dot x x)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  refine ⟨r⁻¹ • x, ?_, ?_⟩
  · unfold unit
    rw [dot_smul_left,dot_smul_right]
    have hh : r*r = dot x x := Real.mul_self_sqrt hpos.le
    rw [← hh]
    field_simp
  intro j
  have hh := congrFun hx j
  change dot (g j) x = 0 at hh
  rw [dot_smul_left,dot_comm x (g j),hh,mul_zero]
def flat {d l} (x : V d) (g : Fin l → V d) : Set (V d) :=
  range (fun a : V l => x + liftV g a)
lemma flat_in_hyperplane {d l} (x : V d) (g : Fin l → V d) (hlt : l < d) :
    ∃ (η : V d) (b : ℝ), unit η ∧ flat x g ⊆ {y | dot η y = b} := by
  obtain ⟨η,hη,hg⟩ := nonzero_normal g hlt
  refine ⟨η,dot η x,hη,?_⟩
  rintro _ ⟨a,rfl⟩
  change dot η (x + ∑ j, a j • g j) = dot η x
  simp [dot_add_right,dot_sum_right,dot_smul_right,hg]
lemma flat_gap {d k} (vc : VolumeContinuity) {K : HC d}
    (hK : Body K) (hgood : Good K) (hk : 2 ≤ k) (hkd : k < d) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ (f g : Fin k → V d) (x : V d), onFrame f →
        vol (project f '' ((K : Set (V d)) ∩ flat x g)) ≤
          c * vol (project f '' (K : Set (V d))) := by
  obtain ⟨c,hc,hc',hgap⟩ := uniform_gap vc hK hgood hk
  refine ⟨c,hc,hc', fun f g x hf => ?_⟩
  obtain ⟨η,b,hη,hs⟩ := flat_in_hyperplane x g hkd
  have hsub : project f '' ((K : Set (V d)) ∩ flat x g) ⊆
      project f '' cut (K : Set (V d)) η b :=
    Set.image_mono (fun _ hx => ⟨hx.1,hs hx.2⟩)
  exact (vol_mono hsub (proj_cut_compact K f η b)).trans (hgap f η b hf hη)
/-- A nonzero real linear functional cannot have a maximum at an interior point. -/
lemma max_on_boundary {d} {Q : Set (V d)} (hQ : IsClosed Q)
    {l : V d →L[ℝ] ℝ} (hl : l ≠ 0) {x : V d} (hx : x ∈ Q)
    (hmax : ∀ y ∈ Q, l y ≤ l x) : x ∈ frontier Q := by
  rw [frontier,hQ.closure_eq]
  refine ⟨hx,?_⟩
  intro hxi
  have hv : ∃ v : V d, 0 < l v := by
    by_contra hh
    push Not at hh
    apply hl
    ext y
    have hh' := hh (-y)
    rw [map_neg] at hh'
    have hh'' := hh y
    change l y = 0
    linarith
  obtain ⟨v,hv⟩ := hv
  let U := (fun t : ℝ => x+t • v) ⁻¹' interior Q
  have hopen : IsOpen U := isOpen_interior.preimage (by fun_prop)
  have hz : (0:ℝ) ∈ U := by simpa [U] using hxi
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hopen 0 hz
  have hhalf : ε/2 ∈ ball (0:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0<ε/2)]
    linarith
  have hy : x+(ε/2) • v ∈ Q := interior_subset (he hhalf)
  have hh := hmax _ hy
  rw [map_add,map_smul,smul_eq_mul] at hh
  nlinarith
lemma frontier_subset_forces {k : ℕ} (hk : 0 < k) {Q : HC k} {C : Set (V k)}
    (hC : IsCompact C) (hc : Convex ℝ C)
    (hsub : C ⊆ (Q : Set (V k))) (hfront : frontier (Q : Set (V k)) ⊆ C) :
    C = (Q : Set (V k)) := by
  let i : Fin k := ⟨0,hk⟩
  let l₀ : V k →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hl₀ : l₀ ≠ 0 := by
    intro h
    have h' := congrArg (fun L : V k →L[ℝ] ℝ => L (Pi.single i (1:ℝ))) h
    simp [l₀] at h'
  obtain ⟨z,hz,hmax⟩ := Q.isCompact.exists_isMaxOn Q.nonempty l₀.continuous.continuousOn
  have hzC := hfront (max_on_boundary Q.isCompact.isClosed hl₀ hz hmax)
  apply Subset.antisymm hsub
  intro x hx
  by_contra hxc
  obtain ⟨l,a,hla,hax⟩ := geometric_hahn_banach_closed_point hc hC.isClosed hxc
  have hl : l ≠ 0 := by
    intro hh
    have hz' := hla z hzC
    rw [hh] at hz' hax
    simp at hz' hax
    linarith
  obtain ⟨y,hy,hymax⟩ := Q.isCompact.exists_isMaxOn Q.nonempty l.continuous.continuousOn
  have hyC := hfront (max_on_boundary Q.isCompact.isClosed hl hy hymax)
  have hh₁ := hla y hyC
  have hh₂ := hymax hx
  exact (not_lt_of_ge hh₂) (hh₁.trans hax)
lemma no_full_boundary_fibers {d k} {K : HC d} (hK : Body K) (hgood : Good K)
    (hk : 2 ≤ k) {f : Fin k → V d} (hf : onFrame f)
    (g : Fin k → V d) (x : V d) (hkd : k < d) :
    ∃ q ∈ frontier (project f '' (K : Set (V d))),
      q ∉ project f '' ((K : Set (V d)) ∩ flat x g) := by
  obtain ⟨η,b,hη,hh⟩ := flat_in_hyperplane x g hkd
  by_contra h
  push Not at h
  have hsub : project f '' ((K : Set (V d)) ∩ flat x g) ⊆
      project f '' cut (K : Set (V d)) η b :=
    Set.image_mono (fun _ hx => ⟨hx.1,hh hx.2⟩)
  have hfront : frontier (projC f K : Set (V k)) ⊆ project f '' cut (K : Set (V d)) η b :=
    fun q hq => hsub (h q hq)
  have he := frontier_subset_forces (by omega : 0<k) (proj_cut_compact K f η b)
    (proj_cut_convex hK f η b) (proj_cut_subset K f η b) hfront
  exact good_no_bad hgood hk ⟨f,η,b,hf,hη,he⟩
end
end MM
