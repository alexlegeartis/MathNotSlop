import Criterion
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace FromHH
open Set Finset
open scoped ContDiff

/-- The jet is not free formal data: on the unit interval its entries are
uniquely the successive Mathlib iterated derivatives of its zeroth entry. -/
theorem jet_matches_iterated (f : Jet) (hf : Smooth f) (j : ℕ) {x : ℝ} (hx : x∈I) :
    iteratedDerivWithin j (f 0) I x=f j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDerivWithin_succ]
    rw [derivWithin_congr (fun y hy ↦ ih hy) (ih hx)]
    exact (hf j x hx).derivWithin ((uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num)) x hx)

noncomputable def sourceJet (f : ℝ→ℝ) : Jet := fun j ↦ iteratedDerivWithin j f I

theorem sourceJet_smooth {f : ℝ→ℝ} (hf : ContDiffOn ℝ ∞ f I) : Smooth (sourceJet f) := by
  intro j x hx
  have hd := hf.differentiableOn_iteratedDerivWithin (m:=j) (by exact_mod_cast (ENat.natCast_lt_top j))
    (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num)) x hx
  change HasDerivWithinAt (iteratedDerivWithin j f I) (iteratedDerivWithin (j+1) f I x) I x
  rw [iteratedDerivWithin_succ]
  exact hd.hasDerivWithinAt

/-- Direct statement on a smooth function and its actual derivatives on [0,1]. -/
theorem actual_derivative_criterion {f : ℝ→ℝ} (hf : ContDiffOn ℝ ∞ f I)
    (hn : NonnegHigh (sourceJet f)) (hg : Growth (sourceJet f)) : Nested (sourceJet f) :=
  derivative_criterion _ (sourceJet_smooth hf) hn hg

theorem actual_endpoint_criterion {f : ℝ→ℝ} (hf : ContDiffOn ℝ ∞ f I)
    (hn : NonnegHigh (sourceJet f))
    (ht : ∀ k≥1, sourceJet f (2*(k+1)) 1≤(mid k-b (k+1))/r k*sourceJet f (2*k+1) (b (k+1))) :
    Nested (sourceJet f) := direct_test _ (sourceJet_smooth hf) hn ht

/-- Conversely a differentiable chain of every order is a smooth function. -/
theorem jet_contDiffOn (f : Jet) (hf : Smooth f) : ContDiffOn ℝ ∞ (f 0) I := by
  apply (contDiffOn_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num))).2
  constructor
  · intro j _
    exact (smooth_cont f hf j).congr (fun x hx ↦ jet_matches_iterated f hf j hx)
  · intro j _
    have h : DifferentiableOn ℝ (f j) I := fun x hx ↦ (hf j x hx).differentiableWithinAt
    exact h.congr (fun x hx ↦ jet_matches_iterated f hf j hx)

theorem U_congr_on (f g : Jet) (h : ∀ j x, x∈I → f j x=g j x) (k : ℕ) : U f k=U g k := by
  unfold U
  have hsum : (∑ j∈Finset.Ico 1 k,d j*f (2*j) (b (j+1)))=
      ∑ j∈Finset.Ico 1 k,d j*g (2*j) (b (j+1)) := by
    apply Finset.sum_congr rfl
    intro j hj; rw [h _ _ (b_mem (j+1))]
  rw [hsum,h 0 _ (by norm_num : (1/2:ℝ)∈I),h _ 1 (by norm_num : (1:ℝ)∈I),h _ _ (b_mem k)]

theorem L_congr_on (f g : Jet) (h : ∀ j x, x∈I → f j x=g j x) (k : ℕ) : L f k=L g k := by
  unfold L
  have hsum : (∑ j∈Finset.Ico 1 k,d j*f (2*j) (mu (j+1)))=
      ∑ j∈Finset.Ico 1 k,d j*g (2*j) (mu (j+1)) := by
    apply Finset.sum_congr rfl
    intro j hj; rw [h _ _ (mu_mem j)]
  rw [hsum,h 0 _ (by norm_num : (1/2:ℝ)∈I),h _ 0 (by norm_num : (0:ℝ)∈I)]

theorem jet_to_source (f : Jet) (hf : Smooth f) (hn : Nested f) :
    ContDiffOn ℝ ∞ (f 0) I ∧ Nested (sourceJet (f 0)) := by
  refine ⟨jet_contDiffOn f hf,?_⟩
  have he : ∀ j x, x∈I → sourceJet (f 0) j x=f j x := fun j x hx ↦ jet_matches_iterated f hf j hx
  intro k hk
  rw [L_congr_on _ f he,L_congr_on _ f he,U_congr_on _ f he,U_congr_on _ f he]
  exact hn k hk

end FromHH
