import AlternateModel
namespace PairSampling
lemma altEnd {p y : Dist} {P : SamplingLaw} (h : AltSpec p y P) (m : ℕ)
    (low : ∀ B, (mass (squareDist p).p B)^2 / 64 ≤ P.real (blockEvent B m))
    (high : ∀ B, P.real (blockEvent B m) ≤ mass (squareDist p).p B) :
    discrepancy (squareDist p) y ≤ 255/256 := by
  let B := positiveGroup (squareDist p) y
  let w := squareDist p
  change mass w.p B - mass y.p B ≤ 255/256
  have hn := mass_nonneg y.nonneg B
  by_cases hb : mass w.p B ≤ 255/256
  · linarith
  have ht := mass_add_compl w.nonneg w.total.summable B
  rw [w.total.tsum_eq] at ht
  have hh : 1/2 < (mass w.p B)^2 := by nlinarith [sq_nonneg (mass w.p B - 1)]
  have h1 : (mass w.p B)^2 / 64 ≤ P.real (blockEvent B m) := low B
  have h2 : P.real (blockEvent Bᶜ m) ≤ mass w.p Bᶜ := high _
  linarith [block_winner_bound h B m]
end PairSampling
