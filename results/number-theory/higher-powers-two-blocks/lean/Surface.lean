import Bad
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
open Polynomial Set Filter Topology
open scoped Polynomial
namespace HB

abbrev PlanePolynomial := Polynomial (Polynomial ℚ)
def evalXY (q : PlanePolynomial) (u v : ℚ) : ℚ :=
  q.eval₂ (Polynomial.evalRingHom u) v

/-- Conditional input: truncated Vojta inequality specialized to the
    product of projective lines and the reduced vertical/horizontal
    grid at 0,...,k-1, infinity and 0,...,l-1, infinity.
    The excluded proper closed locus is represented by a nonzero
    rational polynomial on the affine chart. -/
def VojtaGrid : Prop :=
  ∀ k l : ℕ, 3≤k → 3≤l → ∀ η : ℝ, 0<η →
    ∃ q : PlanePolynomial, q≠0 ∧ ∃ C : ℝ, ∀ U V : ℕ,
      k≤U → l≤V → evalXY q U V≠0 →
      ((k:ℝ)-1-η)*L U+((l:ℝ)-1-η)*L V-C ≤ L (rad (P k l U V))

theorem grid_bound {k l U V : ℕ} (hk : 3≤k) (hl : 3≤l)
    (h : Good k l U V) {C r : ℝ}
    (hr : ((k:ℝ)-1-1/4)*L U+((l:ℝ)-1-1/4)*L V-C ≤ r) :
    (7/12)*L (P k l U V)-C≤r := by
  have hU := L_nonneg (by have := h.1; omega : 0<U)
  have hV := L_nonneg (by have := h.2.1; omega : 0<V)
  have hk' : (3:ℝ)≤k := by exact_mod_cast hk
  have hl' : (3:ℝ)≤l := by exact_mod_cast hl
  have h1 : (7/12:ℝ)*(k:ℝ)≤(k:ℝ)-1-1/4 := by linarith
  have h2 : (7/12:ℝ)*(l:ℝ)≤(l:ℝ)-1-1/4 := by linarith
  have h3 := mul_le_mul_of_nonneg_right h1 hU
  have h4 := mul_le_mul_of_nonneg_right h2 hV
  have h5 := mul_le_mul_of_nonneg_left (log_P_upper (by omega : 0<k) (by omega : 0<l) h) (by norm_num : 0≤(7/12:ℝ))
  linarith

theorem escape_grid (v : VojtaGrid) {k l : ℕ} (hk : 3≤k) (hl : 3≤l) (s : BadSeq k l) :
    ∃ q : PlanePolynomial, q≠0 ∧ ∀ᶠ i in atTop, evalXY q (s.U i) (s.V i)=0 := by
  obtain ⟨q,hq,C,hC⟩ := v k l hk hl (1/4) (by norm_num)
  refine ⟨q,hq,?_⟩
  have hbig := s.large.eventually_ge_atTop (12*(|C|+1))
  have hs := s.small (1/12) (by norm_num)
  filter_upwards [hbig,hs] with i hi hj
  by_contra! hne
  have hg := s.good i
  have hh := grid_bound hk hl hg (hC (s.U i) (s.V i) hg.1 hg.2.1 hne)
  have H (X R C : ℝ) (h1 : 12*(|C|+1)≤X) (h2 : R≤(1/3+1/12)*X)
      (h3 : (7/12)*X-C≤R) : False := by
    have h4 : C≤|C| := le_abs_self C
    linarith only [h1,h2,h3,h4,abs_nonneg C]
  exact H _ _ _ hi hj hh
end HB
