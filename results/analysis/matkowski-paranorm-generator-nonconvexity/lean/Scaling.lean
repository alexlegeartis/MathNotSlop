import Deficit
noncomputable section
namespace Matk
open Set Filter

-- Squared version of the exact square-root identity from the note, so the
-- strict and quantitative comparison needs only rational algebra.
def J (a b : ℝ) := (B a b)^2/((1+a)*(1+b))
theorem d0_sq_formula {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (d0 a b)^2=f0 a*f0 b*J a b := by
  rw [d0_formula ha hb]
  unfold f0 A J
  have ha' : 1+a≠0 := by positivity
  have hb' : 1+b≠0 := by positivity
  field_simp [ha',hb']
  <;> ring
theorem D0_sq_formula {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (D0 s t)^2=s*t*J (invG f0_good s) (invG f0_good t) := by
  unfold D0
  rw [D_phys f0_good hs ht]
  change d0 _ _ ^2=_
  rw [d0_sq_formula (inv_nonneg _ _) (inv_nonneg _ _),g_inv f0_good hs,g_inv f0_good ht]

theorem B_mono_reverse {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ a') (hB : b ≤ b') : B a' b' ≤ B a b := by
  unfold B
  have hh : 1/(1+a'+b') ≤ 1/(1+a+b) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem J_strict_left {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a < a') (hB : b ≤ b') : J a' b' < J a b := by
  have ha':0 ≤ a':=ha.trans hA.le
  have hb':0 ≤ b':=hb.trans hB
  have hD : 0 < (1+a)*(1+b) := by positivity
  have hD' : 0 < (1+a')*(1+b') := by positivity
  have hDen : (1+a)*(1+b)<(1+a')*(1+b') := by
    calc
      _ < (1+a')*(1+b) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hBv := B_mono_reverse ha hb hA.le hB
  have hB0:=B_pos ha hb
  have hB1:=B_pos ha' hb'
  unfold J
  calc
    _ ≤ (B a b)^2/((1+a')*(1+b')) := div_le_div_of_nonneg_right (pow_le_pow_left₀ hB1.le hBv _) hD'.le
    _ < _ := (div_lt_div_iff₀ hD' hD).2 (mul_lt_mul_of_pos_left hDen (sq_pos_of_pos hB0))

theorem J_large_left {a b a' b' : ℝ} (ha : 1/5 ≤ a) (hb : 0 ≤ b)
    (hA : (7/5:ℝ)*a ≤ a') (hB : b ≤ b') :
    J a' b' ≤ (15/16:ℝ)*J a b := by
  have ha0:0 ≤ a:=by linarith
  have ha1 : a ≤ a' := by nlinarith
  have ha':0 ≤ a':=ha0.trans ha1
  have hb':0 ≤ b':=hb.trans hB
  have hD : 0 < (1+a)*(1+b) := by positivity
  have hD' : 0 < (1+a')*(1+b') := by positivity
  have ha2 : 1+a ≤ (15/16:ℝ)*(1+a') := by linarith
  have hDen : (1+a)*(1+b) ≤ (15/16:ℝ)*((1+a')*(1+b')) := by
    calc
      _ ≤ ((15/16:ℝ)*(1+a'))*(1+b') := mul_le_mul ha2 (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hBv := B_mono_reverse ha0 hb ha1 hB
  have hB0:=B_pos ha0 hb
  have hB1:=B_pos ha' hb'
  unfold J
  calc
    _ ≤ (B a b)^2/((1+a')*(1+b')) := div_le_div_of_nonneg_right (pow_le_pow_left₀ hB1.le hBv _) hD'.le
    _ ≤ ((15/16:ℝ)*(B a b)^2)/((1+a)*(1+b)) := by
      apply (div_le_div_iff₀ hD' hD).2
      have hh:=mul_le_mul_of_nonneg_left hDen (sq_nonneg (B a b))
      linarith
    _ = _ := by ring

theorem J_comm (a b : ℝ) : J a b=J b a := by
  unfold J B
  rw [show 1+a+b=1+b+a by ring,mul_comm (1+a) (1+b)]
theorem J_large_right {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 1/5 ≤ b)
    (hA : a ≤ a') (hB : (7/5:ℝ)*b ≤ b') : J a' b' ≤ (15/16:ℝ)*J a b := by
  rw [J_comm a' b',J_comm a b]
  exact J_large_left hb ha hB hA

theorem f0_scale_up_le {a c : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c) :
    f0 (c*a) ≤ c^2*f0 a := by
  have hc0 : 0 ≤ c := by linarith
  have hden : 1+a ≤ 1+c*a := by nlinarith [mul_nonneg (by linarith : 0 ≤ c-1) ha]
  unfold f0
  rw [mul_pow]
  calc
    _ = c^2*(a^2/(1+c*a)) := by ring
    _ ≤ c^2*(a^2/(1+a)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) hden) (sq_nonneg c)

theorem inv_scale_lower {s : ℝ} (hs : 0 ≤ s) : (7/5:ℝ)*invG f0_good s ≤ invG f0_good (2*s) := by
  let a:=invG f0_good s
  have ha : 0 ≤ a:=inv_nonneg _ _
  have hs2 : 0 ≤ 2*s := by positivity
  apply (f0_good.le_iff (by positivity : 0 ≤ (7/5:ℝ)*a) (inv_nonneg _ _)).1
  rw [g_inv f0_good hs2]
  have h := f0_scale_up_le ha (by norm_num : (1:ℝ) ≤ 7/5)
  rw [show f0 a=s from g_inv f0_good hs] at h
  nlinarith

theorem D0_scale_strict {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    D0 (2*s) (2*t)<2*D0 s t := by
  have hs2 : 0 < 2*s := by positivity
  have ht2 : 0 < 2*t := by positivity
  have ha := inv_lt f0_good hs.le hs2.le (show s<2*s by linarith)
  have hb := inv_le f0_good ht.le ht2.le (show t ≤ 2*t by linarith)
  have hJ:=J_strict_left (inv_nonneg f0_good s) (inv_nonneg f0_good t) ha hb
  have hsq : (D0 (2*s) (2*t))^2<(2*D0 s t)^2 := by
    rw [D0_sq_formula hs2.le ht2.le, mul_pow, D0_sq_formula hs.le ht.le]
    nlinarith [mul_lt_mul_of_pos_left hJ (by positivity : 0<4*s*t)]
  by_contra hn
  have hh:=pow_le_pow_left₀ (by linarith [D0_pos hs ht] : 0 ≤ 2*D0 s t) (le_of_not_gt hn) 2
  exact (not_le_of_gt hsq) hh

theorem inv_large {s : ℝ} (hs : 1/24 ≤ s) : 1/5 ≤ invG f0_good s := by
  have hs0 : 0 ≤ s := by linarith
  apply (f0_good.le_iff (by norm_num : (0:ℝ) ≤ 1/5) (inv_nonneg _ _)).1
  rw [g_inv f0_good hs0]
  have hh : f0 (1/5)=1/30 := by norm_num [f0]
  rw [hh]; linarith

theorem D0_scale_quant {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hlarge : 1/24 ≤ max s t) :
    D0 (2*s) (2*t) ≤ (39/20:ℝ)*D0 s t := by
  have hs2 : 0 ≤ 2*s := by positivity
  have ht2 : 0 ≤ 2*t := by positivity
  have ha:=inv_scale_lower hs
  have hb:=inv_scale_lower ht
  have ha' := inv_le f0_good hs hs2 (show s ≤ 2*s by linarith)
  have hb' := inv_le f0_good ht ht2 (show t ≤ 2*t by linarith)
  have hJ : J (invG f0_good (2*s)) (invG f0_good (2*t)) ≤ (15/16:ℝ)*J (invG f0_good s) (invG f0_good t) := by
    by_cases h : s ≤ t
    · rw [max_eq_right h] at hlarge
      exact J_large_right (inv_nonneg _ _) (inv_large hlarge) ha' hb
    · rw [max_eq_left (le_of_not_ge h)] at hlarge
      exact J_large_left (inv_large hlarge) (inv_nonneg _ _) ha hb'
  have hsq : (D0 (2*s) (2*t))^2 ≤ ((39/20:ℝ)*D0 s t)^2 := by
    rw [D0_sq_formula hs2 ht2, mul_pow,D0_sq_formula hs ht]
    have hJ0 : 0 ≤ J (invG f0_good s) (invG f0_good t) := by
      unfold J; have h1:=inv_nonneg f0_good s; have h2:=inv_nonneg f0_good t; positivity
    have hh := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 4*s*t)
    have hh' : 0 ≤ s*t*J (invG f0_good s) (invG f0_good t) := by positivity
    nlinarith
  by_contra hn
  have hh:=pow_lt_pow_left₀ (lt_of_not_ge hn) (by linarith [D0_nonneg hs ht] : 0 ≤ (39/20:ℝ)*D0 s t) (by norm_num : 2≠0)
  exact (not_lt_of_ge hsq) hh

-- Matkowski (2026) Example 2.3 and the classical exact curvature
-- criterion: the addition map for x²/(1+x) is jointly concave. This is
-- the only external mathematical input, not concavity of the perturbation.
-- Continuity at zero extends the known positive-quadrant theorem.
def BaseMidpointConcavity : Prop :=
  ∀ s1 t1 s2 t2 : ℝ, 0 ≤ s1 → 0 ≤ t1 → 0 ≤ s2 → 0 ≤ t2 →
    (D0 s1 t1+D0 s2 t2)/2 ≤ D0 ((s1+s2)/2) ((t1+t2)/2)

#print axioms Matk.D0_sq_formula
#print axioms Matk.J_large_left
#print axioms Matk.D0_scale_strict
#print axioms Matk.D0_scale_quant
