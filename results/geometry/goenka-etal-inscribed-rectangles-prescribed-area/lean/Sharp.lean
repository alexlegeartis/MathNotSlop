import Geometry
namespace PrescribedRectangle
private def negmass (a b : ℝ) := max 0 (-a) + max 0 (-b) + max 0 (a+b)
private lemma mass_ge (a b : ℝ) :
    0 ≤ negmass a b ∧ |a| ≤ negmass a b ∧ |b| ≤ negmass a b ∧
      |a+b| ≤ negmass a b := by
  unfold negmass
  simp only [abs_le]
  have h := le_max_left (0:ℝ) (-a)
  have i := le_max_right (0:ℝ) (-a)
  have j := le_max_left (0:ℝ) (-b)
  have k := le_max_right (0:ℝ) (-b)
  have l := le_max_left (0:ℝ) (a+b)
  have m := le_max_right (0:ℝ) (a+b)
  exact ⟨by linarith, ⟨by linarith,by linarith⟩, ⟨by linarith,by linarith⟩, by linarith,by linarith⟩
private lemma cost (x M t : ℝ) (ht : 0 ≤ t) (hm : t ≤ M) :
    -(max 0 (-x))*M ≤ x*t := by
  nlinarith [mul_nonneg (show 0 ≤ x + max 0 (-x) by linarith [le_max_right (0:ℝ) (-x)]) ht,
    mul_nonneg (le_max_left (0:ℝ) (-x)) (sub_nonneg.mpr hm)]
private lemma det_lower (a b c d : ℝ) :
    -(negmass a b)*negmass c d ≤ a*d-b*c := by
  obtain ⟨h,hc,hd,hs⟩ := mass_ge c d
  rw [abs_le] at hc hd hs
  let m := min 0 (min d (-c))
  have mm : m ≤ 0 := min_le_left _ _
  have md : m ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have mc : m ≤ -c := (min_le_right _ _).trans (min_le_right _ _)
  have bd : d-m ≤ negmass c d := by
    have aux : d - negmass c d ≤ m := le_min (by linarith) (le_min (by linarith) (by linarith))
    linarith
  have bc : -c-m ≤ negmass c d := by
    have aux : -c - negmass c d ≤ m := le_min (by linarith) (le_min (by linarith) (by linarith))
    linarith
  have bm : 0-m ≤ negmass c d := by
    have aux : 0 - negmass c d ≤ m := le_min (by linarith) (le_min (by linarith) (by linarith))
    linarith
  have h3 := cost (-(a+b)) _ _ (sub_nonneg.mpr mm) bm
  rw [neg_neg] at h3
  unfold negmass at *
  linarith only [h3, cost a _ _ (sub_nonneg.mpr md) bd, cost b _ _ (sub_nonneg.mpr mc) bc]
private lemma pay (p a b : ℝ) (h0 : 0 ≤ p) (h1 : 0 ≤ p+a)
    (h2 : 0 ≤ p+b) (h3 : 0 ≤ p+a+b) : max 0 (-a)+max 0 (-b) ≤ p := by
  rcases max_choice (0:ℝ) (-a) with h|h <;> rcases max_choice (0:ℝ) (-b) with k|k <;>
    rw [h,k] <;> linarith
def inSimplex (p : Plane) := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1
theorem simplex_sharp (p u v : Plane) (h : inSimplex p) (hu : inSimplex (p+u))
    (hv : inSimplex (p+v)) (hb : inSimplex (p+u+v)) (hd : dot u v = 0) :
    len u * len v ≤ 1/4 := by
  simp only [inSimplex,Prod.fst_add,Prod.snd_add] at h hu hv hb
  have hsum : negmass u.1 u.2 + negmass v.1 v.2 ≤ 1 := by
    have hh := pay (1-(p.1+p.2)) (-(u.1+u.2)) (-(v.1+v.2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [neg_neg] at hh
    unfold negmass
    linarith [pay _ _ _ h.1 hu.1 hv.1 hb.1, pay _ _ _ h.2.1 hu.2.1 hv.2.1 hb.2.1]
  have hm : negmass u.1 u.2 * negmass v.1 v.2 ≤ 1/4 := by
    nlinarith [(mass_ge u.1 u.2).1,(mass_ge v.1 v.2).1,
      sq_nonneg (negmass u.1 u.2 - negmass v.1 v.2)]
  have he : |u.1*v.2-u.2*v.1| ≤ 1/4 := by
    rw [abs_le]
    constructor <;> nlinarith [det_lower u.1 u.2 v.1 v.2,det_lower v.1 v.2 u.1 u.2]
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  have eq : (len u * len v)^2 = (u.1*v.2-u.2*v.1)^2 := by
    rw [mul_pow,len_sq,len_sq]
    unfold sqLen
    unfold dot at hd
    nlinarith [congrArg (fun x : ℝ => x^2) hd]
  nlinarith
end PrescribedRectangle
