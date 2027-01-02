import SupportNorm
import Mono
namespace Radius269
open Complex Set
open scoped ComplexConjugate
lemma K_neg (x : V) (hx : x∈K) : -x∈K := by
  simpa using K_adm.stable.1 (-1:ℂ) (by simp) x hx
lemma K_J (x : V) (hx : x∈K) : J x∈K := K_adm.stable.2.1 hx
lemma no_herm_T (T : V ≃ₗ[ℂ] V) (h : ∀ x, n (T x)=n x)
    (hs : ∀ x y, form (T x) y = conj (form (T y) x)) : False := by
  have H (x : V) (hx : x∈K) : T x∈K := (n_unit _).1 (by rw [h]; exact (n_unit _).2 hx)
  have H' (x : V) (hx : x∈K) : T.symm x∈K := (n_unit _).1 (by rw [← h (T.symm x),T.apply_symm_apply]; exact (n_unit _).2 hx)
  have e := H _ K_e1
  have f := H _ K_e2
  obtain ⟨he,hf⟩ := columns T (K_sq _ e) (K_sq _ f) (K_sq _ (H' _ K_e1)) (K_sq _ (H' _ K_e2))
  have m := mono T he hf (K_axis e he) (K_axis f hf)
  have wT := H w K_w
  rcases herm T m hs with g|g|g|g
  · apply K_D_bad; simpa [D,g] using wT
  · apply K_D_bad; simpa [D,g] using K_neg _ wT
  · apply K_D_bad; simpa [D,J,g] using K_neg _ (K_J _ wT)
  · apply K_D_bad; simpa [D,J,g] using K_J _ wT
end Radius269
