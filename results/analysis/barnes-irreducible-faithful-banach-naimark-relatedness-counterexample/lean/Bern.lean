import Graph
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
open Filter Finset Set Real
open scoped Topology BigOperators unitInterval
namespace Barnes

-- Classical quasinilpotence in the power-decay form (the spectral-radius
-- formula makes this equivalent to spectral radius zero).
def PowerDecay {R:Type*} [NormedRing R] (T:R):Prop:=
  ∀ s:ℝ,0<s→∀ᶠ n in atTop,‖T^n‖≤s^n

lemma powerDecay_smul {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T:Op X} (h:PowerDecay T) (c:ℂ):PowerDecay (c•T):=by
  intro s hs
  by_cases hc:c=0
  · subst c; filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [zero_pow hn.ne',le_of_lt (pow_pos hs n)]
  have hc0:0<‖c‖:=norm_pos_iff.mpr hc
  filter_upwards [h (s/‖c‖) (div_pos hs hc0)] with n hn
  rw [smul_pow,norm_smul,norm_pow]
  calc
    _ ≤ ‖c‖^n*(s/‖c‖)^n := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by rw [←mul_pow,mul_div_cancel₀ _ hc0.ne']

def psi (y:ℝ):ℝ:=max (y-1/2) 0
def coeff (n j:ℕ):ℝ:= (n.choose j:ℝ)*psi ((j:ℝ)/n)
def bernTerm {R:Type*} [NormedRing R] [NormedAlgebra ℂ R] (n j:ℕ) (T:R):R:=
  (coeff n j:ℂ) • (T^(2*j)*(1-T^2)^(n-j))
def bernOp {R:Type*} [NormedRing R] [NormedAlgebra ℂ R] (n:ℕ) (T:R):R:=
  ∑ j∈range (n+1),bernTerm n j T

lemma psi_nonneg (x:ℝ):0≤psi x:=le_max_right _ _
lemma psi_le_one {x:ℝ} (hx:x≤1):psi x≤1:=max_le (by linarith) zero_le_one
lemma coeff_nonneg (n j:ℕ):0≤coeff n j:=mul_nonneg (by positivity) (psi_nonneg _)
lemma coeff_le {n j:ℕ} (hj:j≤n) : coeff n j≤(n.choose j:ℝ):=by
  unfold coeff
  have H: (j:ℝ)/(n:ℝ)≤1:=div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
  exact (mul_le_mul_of_nonneg_left (psi_le_one H) (by positivity)).trans_eq (mul_one _)
lemma coeff_zero (m j:ℕ) (hj:j≤m):coeff (2*m) j=0:=by
  unfold coeff psi
  have H:(j:ℝ)/((2*m:ℕ):ℝ)≤1/2:=by
    by_cases h:m=0
    · simp [h]
    apply (div_le_iff₀ (by positivity : 0<((2*m:ℕ):ℝ))).mpr
    push_cast; linarith [show (j:ℝ)≤m by exact_mod_cast hj]
  rw [max_eq_right (sub_nonpos.mpr H),mul_zero]

lemma bern_intertwines {X H:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {G:DenseGraph X H} {T:Op X} {S:Op H} (h:G.intertwines T S) (n:ℕ):G.intertwines (bernOp n T) (bernOp n S):=by
  unfold bernOp
  apply DenseGraph.sum
  intro j hj
  unfold bernTerm
  have hp:=DenseGraph.mul (DenseGraph.pow h (2*j)) (DenseGraph.pow (DenseGraph.sub G.one (DenseGraph.pow h 2)) (n-j))
  exact DenseGraph.smul hp (coeff n j:ℂ)

-- Direct sum estimate: no exponential-size coefficient expansion.
-- VI supplied the finite binomial sum lemma; we check it within this file.
lemma bern_norm_bound {A : Type*} [NormedAddCommGroup A] (n : ℕ)
    (f : ℕ → A) {r B : ℝ} (hr : 0 ≤ r)
    (h : ∀ j ∈ range (n+1), ‖f j‖ ≤ (n.choose j : ℝ) * B^(n-j) * r^n) :
    ‖∑ j ∈ range (n+1), f j‖ ≤ ((1+B)*r)^n := by
  calc
    _ ≤ ∑ j ∈ range (n+1), ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n+1), (n.choose j : ℝ) * B^(n-j) * r^n := sum_le_sum h
    _ = _ := by
      rw [← sum_mul, mul_pow, add_pow]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [one_pow]; ring

theorem bern_decay {R:Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℂ R]
    (T:R) (h:PowerDecay T):Tendsto (fun n=>bernOp (2*n) T) atTop (𝓝 0):=by
  let B:=‖1-T^2‖
  let s:ℝ:=1/(2*(1+B))
  have hB:0≤B:=norm_nonneg _
  have hs:0<s:=by unfold s; positivity
  have hs1:s≤1:=(div_le_one (by positivity)).mpr (by nlinarith)
  have he:(1+B)*s=1/2:=by unfold s; field_simp [show 1+B≠0 by positivity]
  obtain ⟨N,hN⟩:=eventually_atTop.mp (h s hs)
  have H:∀ᶠ m:ℕ in atTop, ‖bernOp (2*m) T‖ ≤ (1/2:ℝ)^(2*m):=by
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [←he]; unfold bernOp
    apply bern_norm_bound _ _ hs.le
    intro j hj
    have hj2:j≤2*m:=Nat.lt_succ_iff.mp (mem_range.mp hj)
    by_cases hsmall:j≤m
    · simp only [bernTerm,coeff_zero _ _ hsmall,Complex.ofReal_zero,zero_smul,norm_zero]; positivity
    have hlarge:m≤j:=le_of_lt (lt_of_not_ge hsmall)
    have hT:‖T^(2*j)‖≤s^(2*m):=(hN _ (by omega)).trans (pow_le_pow_of_le_one hs.le hs1 (by omega))
    have hprod:‖T^(2*j)*(1-T^2)^(2*m-j)‖≤s^(2*m)*B^(2*m-j):=
      (norm_mul_le ..).trans (mul_le_mul hT (norm_pow_le ..) (norm_nonneg _) (by positivity))
    unfold bernTerm
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg _ _)]
    calc
      _ ≤ (2*m).choose j * (s^(2*m)*B^(2*m-j)) := mul_le_mul (coeff_le hj2) hprod (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have H0:Tendsto (fun m:ℕ=>(1/2:ℝ)^(2*m)) atTop (𝓝 0):=by
    simp_rw [pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact squeeze_zero_norm' H H0
end Barnes
