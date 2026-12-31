import Body
namespace Void
noncomputable section
def pt (s u d z : ℝ) : P := (s+u,-s^2-2*s*u-d,z)
lemma gap_pt (s u d z t : ℝ) :
    gap t (pt s u d z) = d + (s-t)^2 + 2*(s-t)*u := by
  simp [gap,pt]; ring
lemma quart {s : ℝ} (a : 0 ≤ s) (b : s ≤ 1) : s^4 ≤ s := by
  have q : s^3 ≤ 1 := pow_le_one₀ a b
  nlinarith
lemma aux {s t u : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ s/8) (h : 2*s ≤ t ∨ 2*t ≤ s ∨ s=t) :
    let D := (s-t)^2 + 2*(s-t)*u
    0 ≤ D ∧ s^4*u ≤ 8*D + t^4*(s+u-t) ∧ t*(s-t) ≤ 8*D ∧ -(t*(s-t)) ≤ 8*D := by
  dsimp only
  have a := mul_le_mul_of_nonneg_right (quart hs.le hs') hu
  have b := mul_nonneg (pow_nonneg ht.le 4) hu
  rcases h with h|h|h
  · have c := mul_le_mul_of_nonneg_right (quart ht.le ht') (show 0 ≤ t-s by linarith)
    have e := mul_le_mul_of_nonneg_left hu' (show 0 ≤ t-s by linarith)
    have f := mul_nonneg (show 0 ≤ t-2*s by linarith) ht.le
    have g := mul_nonneg (show 0 ≤ t-2*s by linarith) hs.le
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  · have c := mul_nonneg (pow_nonneg ht.le 4) (show 0 ≤ s-t by linarith)
    have e := mul_nonneg (show 0 ≤ s-t by linarith) hu
    have f := mul_nonneg (show 0 ≤ s-2*t by linarith) hs.le
    have g := mul_nonneg (show 0 ≤ s-2*t by linarith) ht.le
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  · subst t; simp
lemma member (n : ℕ) {u d z : ℝ} (hu : 0 ≤ u) (hu' : u ≤ r n/8)
    (hd : 0 ≤ d) (hd' : d ≤ 4) (hz : z ≤ d) (hl : -z ≤ d + (r n)^4*u/8)
    (hb : -4 ≤ z)
    (hs : |u+z-2| ≤ 8*(d+4-4*z)) : pt (r n) u d z ∈ K := by
  have a := rp n
  have b := ru n
  apply enter
  · simp only [pt]; constructor <;> linarith
  · simp only [pt]; constructor <;> nlinarith
  · exact ⟨hb,hz.trans hd'⟩
  intro m
  have e := rp m
  have f := ru m
  have sp : 2*r n ≤ r m ∨ 2*r m ≤ r n ∨ r n=r m := by
    rcases lt_trichotomy m n with h|h|h
    · exact Or.inl (sep h)
    · subst m; simp
    · exact Or.inr (Or.inl (sep h))
  obtain ⟨h0,h1,h2,h3⟩ := aux a b e f hu hu' sp
  have ht := (mul_le_mul_of_nonneg_right f (abs_nonneg (u+z-2))).trans ((one_mul _).le.trans hs)
  rw [← abs_of_pos e, ← abs_mul, abs_le] at ht
  unfold face
  rw [gap_pt]
  simp only [pt]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
