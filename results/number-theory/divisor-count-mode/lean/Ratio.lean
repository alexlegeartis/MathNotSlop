import Mathlib.Data.Real.Basic
import Mathlib.Tactic
lemma adjacentRatioError {A B F G h C D L m : ℝ} (hm : 0 < m)
    (ha : m ≤ A) (hf : m ≤ F) (hg : |G| ≤ L) (hh : 0 ≤ h)
    (hd : |A-F| ≤ D*h) (he : |B-A-h*G| ≤ C*h^2) :
    |B/A - (1+h*G/F)| ≤ (C/m + D*L/m^2)*h^2 := by
  have ap := hm.trans_le ha
  have fp := hm.trans_le hf
  have eq : B/A - (1+h*G/F) = (B-A-h*G)/A + h*G*(F-A)/(A*F) := by
    field_simp
    <;> ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_nonneg hh,abs_sub_comm F A,
    abs_of_pos ap,abs_of_pos (mul_pos ap fp)]
  calc
    _ ≤ C*h^2/m + h*L*(D*h)/(m*m) := by
      have hCe:0≤C*h^2:=(abs_nonneg _).trans he
      have hDe:0≤D*h:=(abs_nonneg _).trans hd
      have hLe:0≤L:=(abs_nonneg _).trans hg
      have H1:|B-A-h*G|/A≤C*h^2/m := by
        calc
          _≤(C*h^2)/A:=div_le_div_of_nonneg_right he ap.le
          _≤_:=div_le_div_of_nonneg_left hCe hm ha
      have H2:h * |G| * |A-F|/(A*F)≤h*L*(D*h)/(m*m):=by
        have HH:=mul_le_mul (mul_le_mul_of_nonneg_left hg hh) hd (abs_nonneg _) (mul_nonneg hh hLe)
        exact (div_le_div_of_nonneg_right HH (mul_nonneg ap.le fp.le)).trans
          (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hh hLe) hDe) (mul_pos hm hm) (mul_le_mul ha hf hm.le ap.le))
      exact add_le_add H1 H2
    _ = _ := by ring
