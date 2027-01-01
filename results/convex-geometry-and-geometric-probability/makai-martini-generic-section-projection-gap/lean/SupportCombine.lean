import SupportBase
open scoped Topology BigOperators ContDiff
open Set Metric TopologicalSpace
namespace MM
noncomputable section
def mix {I X E : Type} [Fintype I] [AddCommMonoid E] [SMul ℝ E]
    (f₀ : X → E) (f : I → X → E) (c : I → ℝ) (x : X) : E :=
  f₀ x + ∑ i, c i • f i x
lemma mix_smooth {I X E : Type} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f₀ : X → E} {f : I → X → E} (c : I → ℝ)
    (h₀ : ContDiff ℝ n f₀) (h : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (mix f₀ f c) := by
  apply h₀.add
  apply ContDiff.sum
  intro i _
  exact (h i).const_smul (c i)
lemma mix_cont {I X E : Type} [Fintype I] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : X → E} {f : I → X → E} (h₀ : Continuous f₀) (h : ∀ i, Continuous (f i)) :
    Continuous (fun p : (I → ℝ) × X => mix f₀ f p.1 p.2) := by
  unfold mix
  apply (h₀.comp continuous_snd).add
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul ((h i).comp continuous_snd)
lemma dot_sum_left {d} {ι : Type} (s : Finset ι) (p : ι → V d) (u : V d) :
    dot (∑ i ∈ s, p i) u = ∑ i ∈ s, dot (p i) u := by
  rw [dot_comm,dot_sum_right]
  simp only [dot_comm u]
lemma mix_grad {I : Type} [Fintype I] {d}
    {h₀ : V d → ℝ} {g₀ : V d → V d} {h : I → V d → ℝ} {g : I → V d → V d}
    (c : I → ℝ) (hh₀ : Grad h₀ g₀) (hh : ∀ i, Grad (h i) (g i)) :
    Grad (mix h₀ h c) (mix g₀ g c) := by
  intro u v
  have hs : HasDerivAt (fun t : ℝ => ∑ i, c i • h i (u+t • v))
      (∑ i, c i • dot (g i u) v) 0 :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.const_smul (c i) (hh i u v))
  have he : (fun t : ℝ => mix h₀ h c (u+t • v)) =
      (fun t : ℝ => h₀ (u+t • v)) + (fun t : ℝ => ∑ i, c i • h i (u+t • v)) := rfl
  rw [he]
  simpa only [mix,dot_add_left,dot_sum_left,dot_smul_left,smul_eq_mul] using
    HasDerivAt.add (hh₀ u v) hs
lemma mix_fderiv {I : Type} [Fintype I] {d}
    {g₀ : V d → V d} {g : I → V d → V d} (c : I → ℝ) (u : V d)
    (hg₀ : ContDiff ℝ 1 g₀) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    fderiv ℝ (mix g₀ g c) u =
      fderiv ℝ g₀ u + ∑ i, c i • fderiv ℝ (g i) u := by
  have h₀ := ((hg₀.differentiable (by norm_num)) u).hasFDerivAt
  have hs : HasFDerivAt (fun x => ∑ i, c i • g i x) (∑ i, c i • fderiv ℝ (g i) u) u :=
    HasFDerivAt.fun_sum (fun i _ => (((hg i).differentiable (by norm_num)) u).hasFDerivAt.const_smul (c i))
  exact (h₀.add hs).fderiv
lemma curve_mix {I : Type} [Fintype I] {d}
    {h₀ : V d → ℝ} {g₀ : V d → V d} {h : I → V d → ℝ} {g : I → V d → V d}
    (c : I → ℝ) (p : V d × V d) (hg₀ : ContDiff ℝ 1 g₀) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    curve (mix h₀ h c) (mix g₀ g c) p =
      mix (curve h₀ g₀) (fun i => curve (h i) (g i)) c p := by
  unfold curve
  rw [mix_fderiv c p.1 hg₀ hg]
  simp [mix,dot_add_right,dot_sum_right,dot_smul_right,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring
lemma jet_mix {I : Type} [Fintype I] {d}
    {h₀ : V d → ℝ} {g₀ : V d → V d} {h : I → V d → ℝ} {g : I → V d → V d}
    (c : I → ℝ) (u : V d) :
    jet (mix h₀ h c) (mix g₀ g c) u =
      jet h₀ g₀ u + ∑ i, c i • jet (h i) (g i) u := by
  simp only [jet,mix,dot_add_right,dot_sum_right,dot_smul_right,smul_eq_mul,
    add_smul,Finset.sum_smul,mul_smul,smul_add,smul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel
lemma mix_even {I : Type} [Fintype I] {d} {h₀ : V d → ℝ} {h : I → V d → ℝ}
    (c : I → ℝ) (h0 : EvenH h₀) (hh : ∀ i, EvenH (h i)) :
    EvenH (mix h₀ h c) := by
  intro u
  simp only [mix,h0 u,hh _ u]
end
end MM
