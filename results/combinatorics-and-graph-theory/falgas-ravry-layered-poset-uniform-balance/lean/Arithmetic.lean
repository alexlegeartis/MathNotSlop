import Entropy

open Finset BigOperators
namespace Layered

def M3 (a b : ℕ) : ℕ := 2 * 2^a + 2^b - 2
def T3 (a b : ℕ) : ℕ := 2*a+b

def threeCondition (a b : ℕ) : Prop :=
  (M3 a b : ℝ) * Real.log (M3 a b) ≥ (2^a : ℝ) * (T3 a b) * Real.log 2

noncomputable def y3 (a b : ℕ) : ℝ := ((2:ℝ)^b - 2) / 2^a

noncomputable def g3 (x : ℝ) := x * Real.log x

noncomputable def f3 (a b : ℕ) : ℝ :=
  a * y3 a b * Real.log 2 + g3 (2 + y3 a b) - b * Real.log 2

theorem pow2_ge_two {b : ℕ} (hb : 1 ≤ b) : 2 ≤ (2:ℕ)^b := by
  calc 2 = (2:ℕ)^1 := by norm_num
  _ ≤ 2^b := Nat.pow_le_pow_right (by omega) hb

theorem M3_pos (a b : ℕ) : 0 < M3 a b := by
  unfold M3
  have ha : 1 ≤ (2:ℕ)^a := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ (2:ℕ)^b := one_le_pow₀ (by norm_num)
  omega

theorem cast_M3 (a b : ℕ) : (M3 a b : ℝ) = 2 * 2^a + 2^b - 2 := by
  unfold M3
  have h : 2 ≤ 2*(2:ℕ)^a + (2:ℕ)^b := by
    have ha : 1 ≤ (2:ℕ)^a := one_le_pow₀ (by norm_num)
    have hb : 1 ≤ (2:ℕ)^b := one_le_pow₀ (by norm_num)
    omega
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem y3_nonneg (a b : ℕ) (hb : 1 ≤ b) : 0 ≤ y3 a b := by
  apply div_nonneg
  · have hh : (2:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast pow2_ge_two hb
    linarith
  · positivity

theorem y3_pos (a b : ℕ) (hb : 2 ≤ b) : 0 < y3 a b := by
  apply div_pos
  · have hh : (4:ℝ) ≤ (2:ℝ)^b := by
      exact_mod_cast (show 4 ≤ (2:ℕ)^b from calc
        4 = (2:ℕ)^2 := by norm_num
        _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) hb)
    linarith
  · positivity

theorem M3_factor (a b : ℕ) : (M3 a b : ℝ) = (2:ℝ)^a * (2 + y3 a b) := by
  rw [cast_M3,y3]
  field_simp
  ring

theorem threeCondition_iff_f (a b : ℕ) (hb : 1 ≤ b) :
    threeCondition a b ↔ 0 ≤ f3 a b := by
  have hC : (0:ℝ) < 2^a := by positivity
  have hy := y3_nonneg a b hb
  have hY : (0:ℝ) < 2 + y3 a b := by linarith
  unfold threeCondition
  rw [M3_factor,Real.log_mul hC.ne' hY.ne',Real.log_pow]
  unfold T3 f3 g3
  push_cast
  have e : (2:ℝ)^a * ((a:ℝ)*y3 a b*Real.log 2 +
      (2+y3 a b)*Real.log (2+y3 a b) - (b:ℝ)*Real.log 2) =
      (2:ℝ)^a * (2+y3 a b) * ((a:ℝ)*Real.log 2 + Real.log (2+y3 a b)) -
        (2:ℝ)^a * (2*a+b)*Real.log 2 := by ring
  constructor
  · intro h
    apply (mul_nonneg_iff_of_pos_left hC).mp
    rw [e]; linarith
  · intro h
    have hh := (mul_nonneg_iff_of_pos_left hC).mpr h
    rw [e] at hh
    linarith

theorem g3_strictMono {x z : ℝ} (hx : 2 ≤ x) (h : x < z) : g3 x < g3 z := by
  have hxp : 0 < x := by linarith
  have hz : 0 < z := by linarith
  have hl := Real.log_lt_log hxp h
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  unfold g3
  nlinarith [mul_lt_mul_of_pos_left h hlogx,mul_lt_mul_of_pos_left hl hz]

theorem g3_mono {x z : ℝ} (hx : 2 ≤ x) (h : x ≤ z) : g3 x ≤ g3 z := by
  rcases eq_or_lt_of_le h with e|h'
  · rw [e]
  exact (g3_strictMono hx h').le

theorem y3_succ (a b : ℕ) : y3 (a+1) b = y3 a b / 2 := by
  simp [y3,pow_succ,div_div]

theorem f3_succ_lt (a b : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    f3 (a+1) b < f3 a b := by
  have hy := y3_pos a b hb
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hg := g3_strictMono (x:=2 + y3 a b / 2) (z:=2+y3 a b) (by linarith) (by linarith)
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold f3
  rw [y3_succ,Nat.cast_succ]
  have hterm : ((a:ℝ)+1)*(y3 a b/2)*Real.log 2 ≤ a*y3 a b*Real.log 2 := by
    apply mul_le_mul_of_nonneg_right _ hp.le
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') hy.le]
  linarith

theorem f3_antitone {a a' b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (haa : a ≤ a') :
    f3 a' b ≤ f3 a b := by
  induction a',haa using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (f3_succ_lt k b (ha.trans hk) hb).le.trans ih

theorem nat_lt_pow_two (b : ℕ) : b < 2^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ]
    have h : 1 ≤ (2:ℕ)^b := one_le_pow₀ (by norm_num)
    omega

theorem f3_diagonal (b : ℕ) (hb : 1 ≤ b) : 0 < f3 b b := by
  have hB : (0:ℝ)<2^b := by positivity
  have hlt : (b:ℝ) < 2^b := by exact_mod_cast nat_lt_pow_two b
  have hy := y3_nonneg b b hb
  have hg := g3_mono (x:=2) (z:=2+y3 b b) (by norm_num) (by linarith)
  have he : y3 b b = 1 - 2/(2:ℝ)^b := by unfold y3; field_simp
  have hh : (b:ℝ) * (2/(2:ℝ)^b) < 2 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hB).mpr
    linarith
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold f3
  rw [he]
  unfold g3 at hg ⊢
  rw [he] at hg
  nlinarith [mul_lt_mul_of_pos_right hh hl]

theorem f3_b1 (a : ℕ) : 0 < f3 a 1 := by
  simp [f3,y3,g3]
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  linarith

theorem f3_b2 (a : ℕ) : 0 < f3 a 2 := by
  have hy := y3_pos a 2 (by omega)
  have hg := g3_strictMono (x:=2) (z:=2+y3 a 2) (by norm_num) (by linarith)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold f3
  unfold g3 at hg ⊢
  norm_num at *
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg a) hy.le) hl.le]

theorem g3_upper : g3 (5/2) < (7/2)*Real.log 2 := by
  have h : (5/2:ℝ)^5 < (2:ℝ)^7 := by norm_num
  have hh := Real.log_lt_log (show (0:ℝ)<(5/2)^5 by positivity) h
  rw [Real.log_pow,Real.log_pow] at hh
  unfold g3
  linarith

theorem f3_large (b : ℕ) (hb : 8 ≤ b) : f3 (b+1) b < 0 := by
  have hB : (0:ℝ)<2^b := by positivity
  have hy := y3_nonneg (b+1) b (by omega)
  have hhalf : y3 (b+1) b < 1/2 := by
    rw [y3,pow_succ]
    apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^b*2)).mpr
    linarith
  have hg := (g3_strictMono (x:=2+y3 (b+1) b) (z:=5/2) (by linarith) (by linarith)).trans g3_upper
  have hL := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hbr : (8:ℝ) ≤ b := by exact_mod_cast hb
  have hterm : ((b:ℝ)+1)*y3 (b+1) b*Real.log 2 < ((b:ℝ)+1)/2*Real.log 2 := by
    apply mul_lt_mul_of_pos_right _ hL
    nlinarith [mul_lt_mul_of_pos_left hhalf (show (0:ℝ)<b+1 by positivity)]
  unfold f3
  rw [Nat.cast_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr hbr) hL.le]

theorem threeCondition_iff_power (a b : ℕ) :
    threeCondition a b ↔ (2:ℕ)^(2^a*T3 a b) ≤ (M3 a b)^(M3 a b) := by
  have hM : (0:ℝ) < M3 a b := by exact_mod_cast M3_pos a b
  unfold threeCondition
  have h1 : (0:ℝ) < (2:ℝ)^(2^a*T3 a b) := by positivity
  have h2 : (0:ℝ) < (M3 a b : ℝ)^(M3 a b) := by positivity
  have hh := (Real.log_le_log_iff h1 h2)
  rw [Real.log_pow,Real.log_pow] at hh
  push_cast at hh
  constructor
  · intro h
    exact_mod_cast hh.mp h
  · intro h
    apply hh.mpr
    exact_mod_cast h

theorem three_small_comparisons :
    threeCondition 5 3 ∧ ¬ threeCondition 6 3 ∧
    threeCondition 5 4 ∧ ¬ threeCondition 6 4 ∧
    threeCondition 6 5 ∧ ¬ threeCondition 7 5 ∧
    threeCondition 7 6 ∧ ¬ threeCondition 8 6 ∧
    threeCondition 8 7 ∧ ¬ threeCondition 9 7 := by
  simp only [threeCondition_iff_power,M3,T3]
  set_option exponentiation.threshold 20000 in
    norm_num

def allowed (a b : ℕ) : Prop :=
  (b ≤ 2) ∨ (3 ≤ b ∧ b ≤ 4 ∧ a ≤ 5) ∨
    (5 ≤ b ∧ b ≤ 7 ∧ a ≤ b+1) ∨ (8 ≤ b ∧ a=b)

theorem three_classification (a b : ℕ) (hb : 1 ≤ b) (ha : b ≤ a) :
    threeCondition a b ↔ allowed a b := by
  have ha' : 1 ≤ a := hb.trans ha
  by_cases hb1 : b = 1
  · subst b; simp [allowed,threeCondition_iff_f,f3_b1 a |>.le]
  by_cases hb2 : b = 2
  · subst b; simp [allowed,threeCondition_iff_f,f3_b2 a |>.le]
  have hB : 2 ≤ b := by omega
  have monot := fun {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) =>
    f3_antitone hu hB huv
  have bridge (k : ℕ) (hk : 1 ≤ k) (hpass : threeCondition k b)
      (hfail : ¬ threeCondition (k+1) b) :
      threeCondition a b ↔ a ≤ k := by
    rw [threeCondition_iff_f _ _ hb] at hpass hfail ⊢
    constructor
    · intro h
      by_contra hn
      have hh := monot (u:=k+1) (v:=a) (by omega) (by omega)
      exact hfail (h.trans hh)
    · intro h
      exact hpass.trans (monot ha' h)
  obtain ⟨p3,f3',p4,f4,p5,f5,p6,f6,p7,f7⟩ := three_small_comparisons
  by_cases h3 : b=3
  · subst b; rw [bridge 5 (by omega) p3 f3']; simp [allowed]
  by_cases h4 : b=4
  · subst b; rw [bridge 5 (by omega) p4 f4]; simp [allowed]
  by_cases h5 : b=5
  · subst b; rw [bridge 6 (by omega) p5 f5]; simp [allowed]
  by_cases h6 : b=6
  · subst b; rw [bridge 7 (by omega) p6 f6]; simp [allowed]
  by_cases h7 : b=7
  · subst b; rw [bridge 8 (by omega) p7 f7]; simp [allowed]
  have h8 : 8 ≤ b := by omega
  have hh : threeCondition a b ↔ a = b := by
    rw [threeCondition_iff_f _ _ hb]
    constructor
    · intro h
      by_contra hn
      have hw := monot (u:=b+1) (v:=a) (by omega) (by omega)
      linarith [f3_large b h8]
    · intro hab; rw [hab]; exact (f3_diagonal b hb).le
  rw [hh]
  simp [allowed,h8,show ¬ b≤2 by omega,show ¬ b≤4 by omega,show ¬ b≤7 by omega]

end Layered

