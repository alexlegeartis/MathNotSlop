import Cdf
import Quasi
open MeasureTheory Set Filter
noncomputable section
namespace Maxima

/-- Yanev--Chakraborty (2014/2016), equation (2), all n>m>=1.
The only external classical theorem is the local form of Titchmarsh convolution. -/
theorem yanev_chakraborty (titch : TitchmarshPrior) {m n : ℕ} (hm : 1 ≤ m) (hmn : m<n)
    {f : ℝ → ℝ} (pdf : Pdf f) (hp : 0 < f 0)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : ContDiffOn ℝ (Cut n) f (Icc 0 A))
    (hs : OneSign f (expo (f 0) (slope f A)) B)
    (ident : DistributionIdentity f m (n-m)) :
    f =ᵐ[volume.restrict (Ici (0:ℝ))] (fun x=>f 0*Real.exp (-(f 0)*x)) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n-m≠0 by omega)
  have hn : n=m+r+1 := by omega
  rw [hr] at ident
  rw [hn] at hf
  exact raw_characterization titch hm r pdf hp hA hB hf hs (distribution_raw pdf ident)

/-- Quasianalytic germs require no separate one-sided remainder assumption. -/
theorem yanev_chakraborty_quasi (titch : TitchmarshPrior) {m n : ℕ} (hm : 1 ≤ m) (hmn : m<n)
    {f : ℝ → ℝ} (pdf : Pdf f) (hp : 0 < f 0)
    {A : ℝ} (hA : 0 < A) (hf : ∀ K : ℕ, ContDiffOn ℝ K f (Icc 0 A))
    {C : (ℝ→ℝ)→Prop} (hq : QuasiUnique C A) (hcf : C f)
    (hcg : C (expo (f 0) (slope f A))) (ident : DistributionIdentity f m (n-m)) :
    f =ᵐ[volume.restrict (Ici (0:ℝ))] (fun x=>f 0*Real.exp (-(f 0)*x)) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n-m≠0 by omega)
  rw [hr] at ident
  exact quasi_characterization titch hm r pdf hp hA hf hq hcf hcg (distribution_raw pdf ident)

end Maxima
