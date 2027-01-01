import Additive
import Locality

noncomputable section
namespace MixedWright
open Set

/-- Exact quantitative main theorem of the pinned note, including unbounded
open real intervals and zero error parameters. The only three inputs are the
independently published stability/decomposition theorems named in Base.lean. -/
theorem mixed_wright_decomposition
    (mrowiec : Mrowiec2003) (ng : Ng1987) (pales : Pales2003)
    {I : Set ℝ} {f : ℝ → ℝ} {δ ε : ℝ}
    (hI : IsOpen I) (hc : Convex ℝ I) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hf : Mixed I f δ ε) : Decomposition I f δ ε := by
  by_cases hne : I.Nonempty
  · obtain ⟨A,hA1,hA⟩ := global_additive_correction mrowiec ng hI hc hne hd he hf
    let u : ℝ → ℝ := fun x => f x-A x
    have hu : Mixed I u δ ε := mixed_sub_additive hf A
    have hone := oneSided_of_mixed_locally_bounded hc hd he hu hA
    obtain ⟨g,h,l,hg,hb,hl,heq⟩ := pales I u (4*δ) (4*ε) hI hc hne
      (by positivity) (by positivity) hone
    refine ⟨A,g,h,l,hg,?_,hl,?_⟩
    · intro x hx
      have H := hb x hx
      linarith
    · intro x hx
      have H := heq x hx
      dsimp [u] at H
      linarith
  · refine ⟨0,fun _ => 0,fun _ => 0,fun _ => 0,⟨hc,?_⟩,?_,?_,?_⟩
    all_goals
      intro x hx
      exact False.elim (hne ⟨x,hx⟩)

/-- The literal qualitative decomposition asked for in 2001 Problem 4.
Both positive source parameters (and in fact nonnegative) retain full scope. -/
theorem pales_problem4
    (mrowiec : Mrowiec2003) (ng : Ng1987) (pales : Pales2003)
    {I : Set ℝ} {f : ℝ → ℝ} {δ ε : ℝ}
    (hI : IsOpen I) (hc : Convex ℝ I) (hd : 0 < δ) (he : 0 < ε)
    (hf : Mixed I f δ ε) :
    ∃ (A : ℝ →+ ℝ) (g h l : ℝ → ℝ), ConvexOn ℝ I g ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ I, |h x| ≤ B) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ I, ∀ y ∈ I, |l x-l y| ≤ K*|x-y|) ∧
      (∀ x ∈ I, f x=A x+g x+h x+l x) := by
  obtain ⟨A,g,h,l,hg,hb,hl,heq⟩ :=
    mixed_wright_decomposition mrowiec ng pales hI hc hd.le he.le hf
  exact ⟨A,g,h,l,hg,⟨2*δ,by positivity,hb⟩,⟨4*ε,by positivity,hl⟩,heq⟩

/-- Explicitly exhibiting the entire unbounded real line as an allowed domain. -/
theorem mixed_wright_real_line
    (mrowiec : Mrowiec2003) (ng : Ng1987) (pales : Pales2003)
    {f : ℝ → ℝ} {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hf : Mixed univ f δ ε) :
    Decomposition univ f δ ε :=
  mixed_wright_decomposition mrowiec ng pales isOpen_univ convex_univ hd he hf

#print axioms mixed_wright_decomposition
#print axioms pales_problem4
#print axioms mixed_wright_real_line
#print axioms chord_rotation_locally_bounded
#print axioms global_additive_correction
#print axioms oneSided_of_mixed_locally_bounded
#check mixed_wright_decomposition
#check pales_problem4

end MixedWright
