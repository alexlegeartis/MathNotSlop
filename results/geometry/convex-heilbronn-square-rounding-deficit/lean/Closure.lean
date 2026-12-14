import Stability

namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem close_cone (u v z : ℝ × ℝ) (hu : unitBox u) (hv : unitBox v)
    (hden : 1/2≤cross u v) (huZ : 0≤cross u z) (hZv : 0≤cross z v) :
    ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ a+b≤4*(|z.1|+|z.2|) ∧
      (a*u.1+b*v.1,a*u.2+b*v.2)=z := by
  let d := cross u v
  have hd : 0<d := by dsimp [d]; linarith only [hden]
  have cap (x y : ℝ × ℝ) (hy : unitBox y) :
      |cross x y|≤|x.1|+|x.2| := by
    have H := cross_move_left x (0,0) y hy
    simpa [cross,move] using H
  have K : cross z v ≤ |z.1|+|z.2| := (le_abs_self _).trans (cap z v hv)
  have E : cross u z = -(cross z u) := by simp [cross]; ring
  have L : cross u z ≤ |z.1|+|z.2| := by
    rw [E]
    exact (neg_le_abs _).trans (cap z u hu)
  let a := cross z v / d
  let b := cross u z / d
  refine ⟨a,b,div_nonneg hZv hd.le,div_nonneg huZ hd.le,?_,?_⟩
  · have hD : 0 ≤ d - 1/2 := by dsimp [d]; linarith only [hden]
    have hZ : 0 ≤ |z.1| + |z.2| := by positivity
    have hR : |z.1| + |z.2| ≤ 2 * (|z.1| + |z.2|) * d := by
      nlinarith only [mul_nonneg hZ hD]
    have hA : a≤2*(|z.1|+|z.2|) := (div_le_iff₀ hd).2 (K.trans hR)
    have hB : b≤2*(|z.1|+|z.2|) := (div_le_iff₀ hd).2 (L.trans hR)
    linarith only [hA,hB]
  · apply Prod.ext
    · change a*u.1+b*v.1=z.1
      dsimp [a,b,d]
      field_simp [show cross u v ≠ 0 from ne_of_gt hd]
      unfold cross
      ring
    · change a*u.2+b*v.2=z.2
      dsimp [a,b,d]
      field_simp [show cross u v ≠ 0 from ne_of_gt hd]
      unfold cross
      ring

theorem sampled_adjacent_det {u v c d : ℝ × ℝ} {Δ : ℝ}
    (hv : unitBox v) (hc : unitBox c)
    (hcd : cross c d=1) (hu : move u c≤Δ) (hv' : move v d≤Δ)
    (hΔ : Δ≤1/4) : 1/2≤cross u v := by
  have H := cross_move_left u c v hv
  have J := cross_move_right c v d hc
  have h₁ := neg_abs_le (cross u v-cross c v)
  have h₂ := neg_abs_le (cross c v-cross c d)
  linarith only [H,J,h₁,h₂,hu,hv',hcd,hΔ]

#print axioms close_cone
#print axioms sampled_adjacent_det
end OSP.HeilbronnRounding
