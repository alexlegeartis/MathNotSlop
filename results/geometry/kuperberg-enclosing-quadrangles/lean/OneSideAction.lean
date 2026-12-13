import Trapezoid
import Choice

namespace OSP.Kuperberg
open MeasureTheory Set

theorem one_side_action {K : Set (ℝ × ℝ)} {h α a : ℝ}
    (hh₀ : 0≤h) (hh₁ : h<1) (hα₀ : 0≤α) (hα₁ : α≤1) (ha : 0≤a)
    (hbox : ∀ p ∈ K, 0≤p.1 ∧ 0≤p.2 ∧ p.2≤1)
    (hR : ∀ s : ℝ, |s| *max α (1-α)≤h →
        ∀ p ∈ K, p.1+s*p.2≤1+s*α+a) :
    ∃ v₁ v₂ v₃ v₄ : ℝ × ℝ, K⊆convexHull ℝ ({v₁,v₂,v₃,v₄} : Set (ℝ × ℝ)) ∧
      volume (convexHull ℝ ({v₁,v₂,v₃,v₄} : Set (ℝ × ℝ))) =
      ENNReal.ofReal (1-singleGain h |α-1/2| + a) := by
  let o := |α-1/2|
  let m := max α (1-α)
  let r := h/(1/2+o)
  let s := if α≤1/2 then r else -r
  have hm : m=1/2+o := by
    dsimp [m,o]
    by_cases q : α≤1/2
    · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  have o0 : 0≤o := abs_nonneg _
  have den : 0<1/2+o := by linarith
  have hpos : 0≤r := div_nonneg hh₀ den.le
  have Habs : |s| = r := by dsimp [s]; split_ifs <;> simp [abs_of_nonneg hpos]
  have H : |s| *m=h := by rw [Habs,hm]; exact div_mul_cancel₀ _ den.ne'
  have Hg : s*(α-1/2)=-(singleGain h o) := by
    dsimp [s]
    split_ifs with q
    · have eq : o=-(α-1/2) := abs_of_nonpos (by linarith)
      unfold singleGain
      dsimp [r]
      rw [eq]
      ring
    · have eq : o=(α-1/2) := abs_of_nonneg (by linarith)
      unfold singleGain
      dsimp [r]
      rw [eq]
      ring
  let A := 1+s*α+a
  have hem (z : ℝ) (hz : |z|≤m) : -(h)≤s*z := by
    have q := mul_le_mul_of_nonneg_left hz (abs_nonneg s)
    rw [←abs_mul,H] at q
    exact (abs_le.mp q).1
  have hA : 0<A := by
    have q := hem α (by rw [abs_of_nonneg hα₀]; exact le_max_left _ _)
    dsimp [A]; linarith
  have hB : 0<A-s := by
    have q := hem (α-1) (by
      rw [abs_of_nonpos (sub_nonpos.mpr hα₁)]
      have hq : 1-α≤m := le_max_right (α : ℝ) (1-α)
      linarith only [hq])
    dsimp [A]
    nlinarith only [q,ha,hh₁]
  refine ⟨(0,0),(0,1),(A-s,1),(A,0),?_,?_⟩
  · intro p hp
    exact mem_trapezoid hA hB (hbox p hp).1 (hbox p hp).2.1 (hbox p hp).2.2 (hR s (le_of_eq H) p hp)
  · change volume (trapezoid A s) = _
    rw [volume_trapezoid hA hB]
    congr 1
    change A-s/2 = 1-singleGain h o+a
    dsimp [A]
    linarith only [Hg]
#print axioms one_side_action
end OSP.Kuperberg
