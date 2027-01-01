import LiftCoset

namespace Erd980

open Finset
open scoped BigOperators

variable {j : ℕ}

lemma positive_radical_product {e : ℕ} (he : e≠0) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime)
    (b : Binary j) :
    (∏ i : Fin j, positiveRoot (q i : ℚ) (2*e) ^ (e*(b i).val)) =
      positiveRoot (primeProduct q (fun i => (b i).val)) 2 := by
  let y := ∏ i : Fin j, positiveRoot (q i : ℚ) (2*e) ^ (e*(b i).val)
  have hyRe : y = (((∏ i : Fin j, ((q i:ℝ)^(((2*e : ℕ):ℝ)⁻¹))^(e*(b i).val)) : ℝ) : ℂ) := by
    simp only [y,positiveRoot,Rat.cast_natCast,Complex.ofReal_prod,Complex.ofReal_pow]
  have hyIm : y.im = 0 := by rw [hyRe,Complex.ofReal_im]
  have hyPos : 0 ≤ y.re := by
    rw [hyRe,Complex.ofReal_re]
    exact Finset.prod_nonneg (fun _ _ => pow_nonneg (Real.rpow_nonneg (by positivity) _) _)
  have hyPow : y^2 = (primeProduct q (fun i => (b i).val) : ℂ) := by
    dsimp only [y]
    rw [← Finset.prod_pow,primeProduct,Rat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul,show e*(b i).val*2 = (2*e)*(b i).val by ring, pow_mul,
      positiveRoot_pow (by exact_mod_cast (hq i).pos) (mul_ne_zero (by decide) he), Rat.cast_pow]
  exact positiveRoot_unique (primeProduct_pos hq _) (by decide) hyIm hyPos hyPow

/-- The selected quadratic radical is the actual product of the selected dth radicals. -/
lemma binary_root_in_radField (F : IntermediateField ℚ ℂ) {e : ℕ} (he : e≠0)
    {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime) (b : squareSpace F hq) :
    ∏ i : Fin j, radical F (2*e) (fun i => (q i : ℚ)) i ^ (e*(b.val i).val) =
      baseIncl F (2*e) (fun i => (q i : ℚ)) ⟨positiveRoot (primeProduct q (fun i => (b.val i).val)) 2,b.property⟩ := by
  apply Subtype.ext
  change (algebraMap (radField F (2*e) (fun i => (q i : ℚ))) ℂ) (∏ i : Fin j, radical F (2*e) (fun i => (q i : ℚ)) i ^ (e*(b.val i).val)) = positiveRoot (primeProduct q (fun i => (b.val i).val)) 2
  rw [map_prod]
  simp only [map_pow]
  exact positive_radical_product he hq b.val

end Erd980
