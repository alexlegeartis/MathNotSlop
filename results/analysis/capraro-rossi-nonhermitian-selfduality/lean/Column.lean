import Core
open Complex
namespace Radius269
lemma young (x y : ℂ) : 2*(x*y).re ≤ normSq x + normSq y := by
  simp only [Complex.mul_re,Complex.normSq_apply]
  nlinarith [sq_nonneg (x.re-y.re),sq_nonneg (x.im+y.im)]
lemma expand (S : V ≃ₗ[ℂ] V) (x : V) :
    S x = x.1 • S (1,0) + x.2 • S (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp
lemma columns (T : V ≃ₗ[ℂ] V)
    (a : sq (T (1,0)) ≤ 1) (b : sq (T (0,1)) ≤ 1)
    (c : sq (T.symm (1,0)) ≤ 1) (d : sq (T.symm (0,1)) ≤ 1) :
    sq (T (1,0)) = 1 ∧ sq (T (0,1)) = 1 := by
  have e := expand T.symm (T (1,0))
  have g := expand T.symm (T (0,1))
  rw [T.symm_apply_apply] at e g
  have h1 := congrArg (fun v : V => v.1.re) e
  have h2 := congrArg (fun v : V => v.2.re) g
  change (1 : ℂ).re = ((T (1,0)).1 * (T.symm (1,0)).1 + (T (1,0)).2 * (T.symm (0,1)).1).re at h1
  change (1 : ℂ).re = ((T (0,1)).1 * (T.symm (1,0)).2 + (T (0,1)).2 * (T.symm (0,1)).2).re at h2
  rw [Complex.one_re,Complex.add_re] at h1 h2
  have h3 := young (T (1,0)).1 (T.symm (1,0)).1
  have h4 := young (T (1,0)).2 (T.symm (0,1)).1
  have h5 := young (T (0,1)).1 (T.symm (1,0)).2
  have h6 := young (T (0,1)).2 (T.symm (0,1)).2
  unfold sq at *
  constructor <;> linarith
end Radius269
