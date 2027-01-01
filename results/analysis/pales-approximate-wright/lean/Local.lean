import Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Positivity
namespace Pales
open Set
theorem constant_on_interval {I ε δ f} (H : Wright I ε δ f) (he : 0 ≤ ε) {a b : ℝ}
    (hab : a < b) (hsub : Ioo a b ⊆ I) :
    ConstantWright (Ioo a b) (2*δ+ε*(b-a)/2) f := by
  intro x hx y hy t ht
  have hxy : |x-y| ≤ b-a := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hT : 4*t*(1-t) ≤ 1 := by nlinarith [sq_nonneg (2*t-1)]
  have hM : 4*ε*t*(1-t)*|x-y| ≤ ε*(b-a) := by
    calc
      _ = ε*((4*t*(1-t))*|x-y|) := by ring
      _ ≤ ε*(1*(b-a)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hT hxy (abs_nonneg _) zero_le_one) he
      _ = _ := by ring
  linarith [H x (hsub hx) y (hsub hy) t ht]
theorem local_decomp (M : MrowiecInput) (N : NgInput)
    {I ε δ f} (H : Wright I ε δ f) (he : 0 ≤ ε) (hd : 0 ≤ δ) {a b : ℝ}
    (hab : a < b) (hsub : Ioo a b ⊆ I) :
    ∃ (A : ℝ →+ ℝ) (g : ℝ → ℝ) (B : ℝ),
      ConvexOn ℝ (Ioo a b) g ∧ ∀ x ∈ Ioo a b, |f x-A x-g x| ≤ B := by
  obtain ⟨θ,hθ,hM⟩ := M
  have hc : 0 ≤ 2*δ+ε*(b-a)/2 := by positivity
  obtain ⟨w,hw,hb⟩ := hM a b hab _ hc f (constant_on_interval H he hab hsub)
  obtain ⟨A,g,hg,hag⟩ := N a b hab w hw
  refine ⟨A,g,θ*(2*δ+ε*(b-a)/2),hg,fun x hx => ?_⟩
  have Eq : f x-A x-g x = f x-w x := by rw [hag x hx]; ring
  simpa only [Eq] using hb x hx
theorem convex_bounded {a b c d : ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Ioo a b) g) (hs : Icc c d ⊆ Ioo a b) :
    BoundedOn (Icc c d) g := by
  have hC : ContinuousOn (fun x => |g x|) (Icc c d) :=
    ((hg.continuousOn isOpen_Ioo).mono hs).abs
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hC
  exact ⟨C,fun x hx => hC (mem_image_of_mem _ hx)⟩
theorem local_bounded {f g : ℝ → ℝ} {A : ℝ →+ ℝ} {a b c d B : ℝ}
    (hg : ConvexOn ℝ (Ioo a b) g)
    (hB : ∀ x ∈ Ioo a b, |f x-A x-g x| ≤ B)
    (hs : Icc c d ⊆ Ioo a b) :
    BoundedOn (Icc c d) (fun x => f x-A x) := by
  obtain ⟨C,hC⟩ := convex_bounded hg hs
  refine ⟨B+C,fun x hx => ?_⟩
  change |f x-A x| ≤ B+C
  calc
    _ = |(f x-A x-g x)+g x| := by ring_nf
    _ ≤ |f x-A x-g x| + |g x| := abs_add_le _ _
    _ ≤ _ := add_le_add (hB x (hs hx)) (hC x hx)
end Pales
