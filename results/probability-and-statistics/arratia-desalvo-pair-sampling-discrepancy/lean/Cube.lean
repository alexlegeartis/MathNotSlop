import Weights
namespace PairSampling
lemma cube_mass_bound (p : Dist) (B : Set ℕ) :
    mass (fun i => p.p i ^ 3) B ≤ Real.sqrt (sqTotal p) * sqTotal p := by
  let g := fun i => Real.sqrt (sqTotal p) * p.p i ^ 2
  have hg : Summable g := (sq_summable p).mul_left _
  have hn (i : ℕ) : 0 ≤ p.p i ^ 3 := pow_nonneg (p.nonneg i) _
  have h (i : ℕ) : p.p i ^ 3 ≤ g i := by
    have hs : p.p i ^ 2 ≤ sqTotal p := by
      unfold sqTotal
      simpa only [mass_singleton] using
        (mass_le_total (f:=fun j => p.p j ^ 2) (fun _ => sq_nonneg _) (sq_summable p) {i})
    have hi := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (p.nonneg i)] at hi
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  have hc := Summable.of_nonneg_of_le hn h hg
  refine (mass_le_total hn hc B).trans ((Summable.tsum_le_tsum h hc hg).trans_eq ?_)
  exact (sq_summable p).tsum_mul_left _
end PairSampling
