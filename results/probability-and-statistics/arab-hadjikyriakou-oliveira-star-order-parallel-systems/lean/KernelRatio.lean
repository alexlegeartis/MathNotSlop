import Kernel
open Real Set
namespace StarEndpoint
noncomputable section
def K (t r : ℝ) := t / (exp (r*t)-1)
lemma K_pos {t r : ℝ} (ht : 0 < t) (hr : 0 < r) : 0 < K t r :=
  div_pos ht (den_pos hr ht)
lemma K_ratio {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    AntitoneOn (fun r => K t r / K s r) (Ioi 0) := by
  have he (r : ℝ) : K t r / K s r = t/s * R s t r := by
    unfold K R
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  intro x hx y hy hxy
  change K t y / K s y ≤ K t x / K s x
  rw [he, he]
  exact mul_le_mul_of_nonneg_left (ranti hs hst hx hy hxy)
    (div_nonneg (hs.trans_le hst).le hs.le)
lemma K_cut {s t a r : ℝ} (hs : 0 < s) (hst : s ≤ t) (ha : 0 < a) (hr : 0 < r) :
    (r ≤ a → 0 ≤ K t r - (K t a / K s a) * K s r) ∧
    (a ≤ r → K t r - (K t a / K s a) * K s r ≤ 0) := by
  constructor
  · intro h
    exact sub_nonneg.mpr ((le_div_iff₀ (K_pos hs hr)).mp (K_ratio hs hst hr ha h))
  · intro h
    exact sub_nonpos.mpr ((div_le_iff₀ (K_pos hs hr)).mp (K_ratio hs hst ha hr h))
end
end StarEndpoint
