import Local

noncomputable section
open scoped BigOperators Topology
open Filter Finset

namespace LS

theorem low_pos {p : ℝ} (hp : 2 ≤ p) : 0 < low p := by
  unfold low
  have hp2 : 0 < p^2 := by positivity
  rw [sub_pos, div_lt_iff₀ hp2]
  nlinarith

theorem low_le_one {p : ℝ} (hp : 2 ≤ p) : low p ≤ 1 := by
  unfold low
  have : 0 ≤ 1/p^2 := by positivity
  linarith

theorem U_lt_L {p : ℝ} (hp : 2 ≤ p) : U p < L p := by
  let t := p-2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have h1 : 0 < (p+1)^2 := by positivity
  have hpow : 1 < p^4 := by exact pow_base_gt_one (by linarith) (by norm_num)
  have h2 : 0 < p^4-1 := by linarith
  have h3 : 0 < (p^2+p+1)^2 := by positivity
  have hden : 0 < (p+1)^2*(p^4-1)*(p^2+p+1)^2 := by positivity
  have he : (L p - U p)*((p+1)^2*(p^4-1)*(p^2+p+1)^2) =
      p*(44+348*t+540*t^2+377*t^3+138*t^4+26*t^5+2*t^6) := by
    unfold L U
    field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3,
      show p+1 ≠ 0 by linarith, show p^2+p+1 ≠ 0 by positivity]
    dsimp [t]
    ring
  have hpoly : 0 < p*(44+348*t+540*t^2+377*t^3+138*t^4+26*t^5+2*t^6) := by
    have hp0 : 0 < p := by linarith
    positivity
  have hmul : 0 < (L p-U p)*((p+1)^2*(p^4-1)*(p^2+p+1)^2) := he ▸ hpoly
  by_contra! h
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hden.le
  linarith

-- none represents infinity; some n represents the positive integer n+1.
def F (p : ℝ) (k : Option ℕ) : ℝ :=
  match k with
  | none => low p
  | some n => localF p (n+1)

theorem F_ge_low {p : ℝ} (hp : 2 ≤ p) (k : Option ℕ) : low p ≤ F p k := by
  cases k with
  | none => exact le_rfl
  | some n => exact local_ge_low hp (by omega)

theorem F_le_one {p : ℝ} (hp : 2 ≤ p) (k : Option ℕ) : F p k ≤ 1 := by
  cases k with
  | none => exact low_le_one hp
  | some n => exact (local_nonneg_le_one hp (by omega)).2

theorem F_pos {p : ℝ} (hp : 2 ≤ p) (k : Option ℕ) : 0 < F p k :=
  (low_pos hp).trans_le (F_ge_low hp k)

theorem F_one_eq (p : ℝ) : F p (some 0) = localF p 1 := rfl

theorem F_ne_one_le_U {p : ℝ} (hp : 2 ≤ p) {k : Option ℕ} (hk : k ≠ some 0) :
    F p k ≤ U p := by
  cases k with
  | none => exact low_le_U hp
  | some n =>
    have hn : n ≠ 0 := by
      intro h; exact hk (by simp [h])
    exact local_ge2_le_U hp (by omega)

theorem F_le_binary {p : ℝ} (hp : 2 ≤ p) (k : Option ℕ) :
    F p k ≤ F p (some 0) := by
  by_cases hk : k = some 0
  · rw [hk]
  · exact (F_ne_one_le_U hp hk).trans
      ((U_lt_L hp).le.trans (local_one_ge_L hp))

theorem F_lt_binary {p : ℝ} (hp : 2 ≤ p) {k : Option ℕ} (hk : k ≠ some 0) :
    F p k < F p (some 0) :=
  (F_ne_one_le_U hp hk).trans_lt ((U_lt_L hp).trans_le (local_one_ge_L hp))

theorem L_pos {p : ℝ} (hp : 2 ≤ p) : 0 < L p := by
  have h := low_pos hp
  exact h.trans_le ((low_le_U hp).trans (U_lt_L hp).le)

theorem U_pos {p : ℝ} (hp : 2 ≤ p) : 0 < U p :=
  (low_pos hp).trans_le (low_le_U hp)

theorem ratio_nonbinary {p : ℝ} (hp : 2 ≤ p) {k : Option ℕ} (hk : k ≠ some 0) :
    F p k / F p (some 0) ≤ U p/L p := by
  have hT := F_pos hp (some 0)
  have hU := U_pos hp
  have hL := L_pos hp
  calc
    F p k / F p (some 0) ≤ U p / F p (some 0) :=
      div_le_div_of_nonneg_right (F_ne_one_le_U hp hk) hT.le
    _ ≤ U p / L p :=
      div_le_div_of_nonneg_left hU.le hL (local_one_ge_L hp)

def ell (p : ℝ) : ℝ := (2*p+1)/(p^3*(p+2))

theorem ell_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ ell p := by
  unfold ell; positivity

theorem ell_lt {p : ℝ} (hp : 2 ≤ p) : ell p < 2/p^3 := by
  unfold ell
  have h1 : 0 < p^3 := by positivity
  have h2 : 0 < p^3*(p+2) := by positivity
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

theorem ell_le_one {p : ℝ} (hp : 2 ≤ p) : ell p ≤ 1 := by
  exact (ell_lt hp).le.trans (by
    have h1 : 0 < p^3 := by positivity
    rw [div_le_iff₀ h1]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hp 3
    norm_num at h
    linarith)

theorem ratio_identity {p : ℝ} (hp : 2 ≤ p) :
    low p/(1-1/(p+1)^2) = 1-ell p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p+1 := by linarith
  have hp2 : 0 < p+2 := by linarith
  have hh : 0 < 1-1/(p+1)^2 := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  have hh' : 1-1/(p+1)^2 = p*(p+2)/(p+1)^2 := by
    field_simp
    <;> ring
  unfold low ell
  rw [hh', div_div_eq_mul_div]
  field_simp [ne_of_gt hp0, ne_of_gt hp1, ne_of_gt hp2]
  <;> ring

theorem ratio_ge_tail {p : ℝ} (hp : 2 ≤ p) (k : Option ℕ) :
    1-ell p ≤ F p k / F p (some 0) := by
  have hT := F_pos hp (some 0)
  rw [← ratio_identity hp]
  calc
    low p/(1-1/(p+1)^2) ≤ low p/F p (some 0) :=
      div_le_div_of_nonneg_left (low_pos hp).le hT (local_one_le_first hp)
    _ ≤ F p k/F p (some 0) :=
      div_le_div_of_nonneg_right (F_ge_low hp k) hT.le

end LS
