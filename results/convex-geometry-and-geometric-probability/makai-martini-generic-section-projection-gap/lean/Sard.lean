import Incidence
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
open scoped Topology BigOperators
open Set Metric MeasureTheory
namespace MM
noncomputable section
/-- Classical regular-level theorem and lower-dimensional image nullity:
    Guillemin–Pollack (1974), Ch. 1 §4 p. 21, Ch. 2 §3 pp. 68–69, Appendix 1 Mini-Sard p. 205.
    Euclidean C¹ charts suffice because the source dimension is smaller. -/
def RegularZeroImageNull : Prop :=
  ∀ (I P : Type) [Fintype I] [Fintype P] (m : ℕ),
    Fintype.card P < m →
    ∀ F : (I → ℝ) × (P → ℝ) → V m, ContDiff ℝ 1 F →
      (volume : Measure (I → ℝ))
        (Prod.fst '' {z | F z = 0 ∧ Function.Surjective (fderiv ℝ F z)}) = 0
def affineF {I P : Type} [Fintype I] {m : ℕ}
    (A : I → (P → ℝ) → V m) (b : (P → ℝ) → V m)
    (z : (I → ℝ) × (P → ℝ)) : V m :=
  b z.2 + ∑ i, z.1 i • A i z.2
lemma affineF_smooth {I P : Type} [Fintype I] [Fintype P] {m : ℕ}
    {A : I → (P → ℝ) → V m} {b : (P → ℝ) → V m}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (affineF A b) := by
  unfold affineF
  apply (hb.comp contDiff_snd).add
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).smul ((hA i).comp contDiff_snd)
lemma affineF_deriv_onto {I P : Type} [Fintype I] [Fintype P] {m : ℕ}
    {A : I → (P → ℝ) → V m} {b : (P → ℝ) → V m}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hb : ContDiff ℝ 1 b)
    (c : I → ℝ) (p : P → ℝ)
    (hs : ∀ y : V m, ∃ u : I → ℝ, (∑ i, u i • A i p) = y) :
    Function.Surjective (fderiv ℝ (affineF A b) (c,p)) := by
  intro y
  obtain ⟨u,hu⟩ := hs y
  let F := affineF A b
  let path : ℝ → (I → ℝ) × (P → ℝ) := fun t => (c+t • u,p)
  have hdiff : Differentiable ℝ F := (affineF_smooth hA hb).differentiable (by norm_num)
  have hpath₁ : HasDerivAt (fun t : ℝ => c+t • u) u 0 := by
    simpa using HasDerivAt.const_add c ((hasDerivAt_id (0:ℝ)).smul_const u)
  have hpath : HasDerivAt path (u,0) 0 :=
    hpath₁.prodMk (hasDerivAt_const (0:ℝ) p)
  have h0 : path 0 = (c,p) := by simp [path]
  have hder := (hdiff (c,p)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath h0.symm
  have he : (fun t => F (path t)) = fun t : ℝ => F (c,p) + t • y := by
    funext t
    change b p + ∑ i, (c+t • u) i • A i p = _ 
    rw [show F (c,p) = b p + ∑ i, c i • A i p by rfl]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
      Finset.sum_add_distrib,← Finset.smul_sum,hu]
    abel
  have hdy : HasDerivAt (fun t => F (path t)) y 0 := by
    rw [he]
    simpa using HasDerivAt.const_add (F (c,p)) ((hasDerivAt_id (0:ℝ)).smul_const y)
  exact ⟨(u,0),HasDerivAt.unique hder hdy⟩
theorem regularAvoidance_of_null (hn : RegularZeroImageNull) : RegularAvoidance := by
  intro I P _ _ m hdim A b hA hb S hs r hr
  let F := affineF A b
  let N := Prod.fst '' {z | F z = 0 ∧ Function.Surjective (fderiv ℝ F z)}
  have hN : (volume : Measure (I → ℝ)) N = 0 := hn I P m hdim F (affineF_smooth hA hb)
  have hball : ¬ ball (0 : I → ℝ) r ⊆ N := by
    intro hsub
    have hp : (volume : Measure (I → ℝ)) (ball 0 r) ≠ 0 := isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr hr)
    exact hp (measure_mono_null hsub hN)
  obtain ⟨c,hc,hcn⟩ := not_subset.mp hball
  refine ⟨c,by simpa [mem_ball,dist_eq_norm] using hc,?_⟩
  intro p hp hf
  apply hcn
  exact ⟨(c,p),⟨hf, affineF_deriv_onto hA hb c p (hs p hp)⟩,rfl⟩
end
end MM
