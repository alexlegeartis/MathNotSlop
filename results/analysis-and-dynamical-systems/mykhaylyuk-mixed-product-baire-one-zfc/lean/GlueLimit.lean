import Assemble
open Set Filter Topology
namespace Mykh
variable {ι : Type*} [LinearOrder ι]
lemma glue_limit (c : ℕ → Finset ι → Words ι) (hc : ∀ n, Supported (c n))
    (deg : ℕ → Finset ι → ℕ) (hd : ∀ n A d, deg n A ≤ d → ∀ β v, c n A d β v = 0)
    (a : E ι) (D : ℕ → ℕ)
    (hD : ∀ᶠ n in atTop, ∀ A ∈ (support a).powerset, deg n A ≤ D n)
    (p : Finset ι → ℝ)
    (hp : ∀ A ∈ (support a).powerset,
      Tendsto (fun n => ∑ d ∈ Finset.range (deg n A), HPoly d (c n A d) a) atTop (𝓝 (p A))) :
    Tendsto (fun n => ∑ d ∈ Finset.range (D n), HPoly d (glue (c n) d) a)
      atTop (𝓝 (∑ A ∈ (support a).powerset, p A)) := by
  apply (tendsto_finsetSum (support a).powerset hp).congr'
  filter_upwards [hD] with n hn
  exact (glue_truncate (c n) (hc n) (deg n) (hd n) a (D n) hn).symm

lemma glue_cutoff (deg : ℕ → Finset ι → ℕ) (a : E ι) (D : ℕ → ℕ)
    (hD : ∀ᶠ n in atTop, (support a).powerset.sup (deg n) ≤ D n) :
    ∀ᶠ n in atTop, ∀ A ∈ (support a).powerset, deg n A ≤ D n := by
  filter_upwards [hD] with n hn
  exact fun A ha => (Finset.le_sup (f:=deg n) ha).trans hn
end Mykh
