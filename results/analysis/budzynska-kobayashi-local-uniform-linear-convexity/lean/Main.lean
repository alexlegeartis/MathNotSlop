import Quantitative
import Modulus
open Set
namespace BK
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] [UniformConvexSpace X]

/-- The classical Milman–Pettis theorem, restricted to the actual complex space X. -/
def MP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  CompleteSpace X → UniformConvexSpace X → Reflexive X

/-- Milman–Pettis theorem (real or complex spaces), specialized to X.
The separate DTV hypothesis is precisely the established two-point
Lempert equality/attainment theorem for a reflexive complex Banach ball. -/
theorem explicit_modulus [Nontrivial X] (hMP : MP X) (hDTV : Reflexive X → DTV X)
    {R₁ R₂ R₃ e₁ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : R₂ ≤ R₃) (he₁ : 0 < e₁) :
    let δ := modulus X (sep R₁ R₂ R₃ e₁)
    0 < δ ∧ δ ≤ sep R₁ R₂ R₃ e₁/2 ∧ 0 < D R₁ R₃ δ ∧
    ∀ z ∈ B X, ∀ x ∈ B X, ∀ y ∈ B X, ∀ R ∈ Icc R₂ R₃,
      kob 0 z ≤ R₁ → kob z x ≤ R → kob z y ≤ R → e₁*R ≤ kob x y →
      kob z (mid x y) ≤ (1-D R₁ R₃ δ)*R := by
  let δ := modulus X (sep R₁ R₂ R₃ e₁)
  obtain ⟨hd,hd'⟩ := sep_pos_lt_one hR₁ hR₂ hR₃ he₁
  obtain ⟨hδ,hδ'⟩ := mod_pos_le (X:=X) hd hd'
  exact ⟨hδ,hδ',quantitative (hDTV (hMP inferInstance inferInstance)) hR₁ hR₂ hR₃ he₁ hδ (by linarith)
    (fun _ _ h₁ h₂ h₃ => mod_bound h₁ h₂ h₃)⟩

/-- Literal source definition (2.3)-(2.4), including the two separation
endpoints, the fixed center w, and uniformity over the radius interval. -/
def LocalUniformLinearConvex (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∃ w ∈ B X, ∀ R₁ R₂ R₃ e₁ e₂ : ℝ, 0 < R₁ → 0 < R₂ → R₂ ≤ R₃ →
    0 < e₁ → e₁ ≤ e₂ → e₂ < 2 →
    ∃ D' > (0:ℝ), ∀ z ∈ B X, ∀ x ∈ B X, ∀ y ∈ B X,
      ∀ R ∈ Icc R₂ R₃, ∀ e ∈ Icc e₁ e₂,
      kob w z ≤ R₁ → kob z x ≤ R → kob z y ≤ R → e*R ≤ kob x y →
      kob z (mid x y) ≤ (1-D')*R

/-- The stronger arbitrary-basepoint version; for a nonzero space its
modulus uses only R₁+k(0,w), R₂, R₃, e₁ and the norm modulus. -/
theorem all_basepoints (hMP : MP X) (hDTV : Reflexive X → DTV X)
    {w : X} (hw : w ∈ B X) {R₁ R₂ R₃ e₁ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : R₂ ≤ R₃) (he₁ : 0 < e₁) :
    ∃ D' > (0:ℝ), ∀ z ∈ B X, ∀ x ∈ B X, ∀ y ∈ B X, ∀ R ∈ Icc R₂ R₃,
      kob w z ≤ R₁ → kob z x ≤ R → kob z y ≤ R → e₁*R ≤ kob x y →
      kob z (mid x y) ≤ (1-D')*R := by
  have hD := hDTV (hMP inferInstance inferInstance)
  rcases subsingleton_or_nontrivial X with hS | hN
  · letI := hS
    refine ⟨1,zero_lt_one,?_⟩
    intro z hz x hx y hy R hR hwz hzx hzy hxy
    rw [Subsingleton.elim y x,kob_self hx] at hxy
    exact (not_lt_of_ge hxy (mul_pos he₁ (hR₂.trans_le hR.1))).elim
  · letI := hN
    let P := R₁+kob 0 w
    have hP : 0 < P := by unfold P; linarith [kob_nonneg_of_mem hD zero_B hw]
    obtain ⟨hδ,hδ',hpos,h⟩ := explicit_modulus hMP hDTV hP hR₂ hR₃ he₁
    refine ⟨_,hpos,?_⟩
    intro z hz x hx y hy R hR hwz hzx hzy hxy
    have hz0 : kob 0 z ≤ P := by
      have hh := kob_triangle hD zero_B hw hz
      unfold P; linarith
    exact h z hz x hx y hy R hR hz0 hzx hzy hxy

/-- Budzyńska (2003), Remark 4.2, affirmative, under two explicitly
stated classical results. No target-specific or quantitative input. -/
theorem budzynska (hMP : MP X) (hDTV : Reflexive X → DTV X) :
    LocalUniformLinearConvex X := by
  refine ⟨0,zero_B,?_⟩
  intro R₁ R₂ R₃ e₁ e₂ hR₁ hR₂ hR₃ he₁ he₁₂ he₂
  obtain ⟨D',hD',h⟩ := all_basepoints hMP hDTV (zero_B : (0:X) ∈ B X) hR₁ hR₂ hR₃ he₁
  refine ⟨D',hD',?_⟩
  intro z hz x hx y hy R hR e he hz0 hzx hzy hxy
  exact h z hz x hx y hy R hR hz0 hzx hzy
    ((mul_le_mul_of_nonneg_right he.1 (hR₂.trans_le hR.1).le).trans hxy)

#check @BK.MP
#check @BK.DTV
#check @BK.budzynska
#check @BK.explicit_modulus
#check @BK.all_basepoints
#check @BK.quantitative
#print axioms explicit_modulus
#print axioms all_basepoints
#print axioms budzynska
#print axioms quantitative
#print axioms mod_pos_all
#print axioms mod_pos_le
#print axioms propagate
#print axioms circle_slack
#print axioms disk_pick
#print axioms radial
#print axioms cara_eq_kob
#print axioms separation
end
end BK
