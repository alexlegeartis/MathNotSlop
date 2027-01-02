import Scalar
open Real
namespace TkScalar
lemma threshold_aux {a b h g : ℝ} (hb : 0 ≤ b) (hba : b < a) (hhg : h ≤ g)
    (lo : 2798929/288000 ≤ g) (slope_bd : g-h ≤ 800/237*(a-b)) :
    h-a < g-b ∧ 0 < a*(g-b)-b*(h-a) ∧
      ((g-b)-(h-a))/(a*(g-b)-b*(h-a)) < 49/108 := by
  have lo' : 2798929/288000*(a-b) ≤ a*(g-b)-b*(h-a) := by
    linarith only [mul_nonneg hb (sub_nonneg.mpr hhg),
      mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr hba.le)]
  have pos : 0 < a*(g-b)-b*(h-a) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (sub_pos.mpr hba)) lo'
  refine ⟨by linarith, pos, (div_lt_iff₀ pos).mpr ?_⟩
  linarith only [lo',slope_bd,hba]
lemma threshold {u t : ℝ} (hu : 0 < u) (hut : u < t) (ht : t ≤ π/20) :
    let a := sin t ^ 2
    let b := sin u ^ 2
    let c := H t - a
    let d := H u - b
    b < a ∧ c < d ∧ 0 < a*d-b*c ∧ (d-c)/(a*d-b*c) < 49/108 := by
  obtain ⟨hab,hg,sb⟩ := TkScalar.compare hu hut ht
  obtain ⟨p,_,lo,_⟩ := bounds hu (hut.le.trans ht)
  exact ⟨hab,threshold_aux p.le hab hg lo sb⟩
lemma rescale_H {n : ℝ} (hn : 0 < n) : H (π/n) = n^2 * sin (π/n)^2 := by
  unfold H
  have hp := pi_pos
  field_simp
  <;> ring
end TkScalar
