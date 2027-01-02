import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
open scoped ENNReal NNReal
open Filter Set Finset Topology
namespace Sofi

def sN (n : ℕ) : ℕ := n + 3
def s (n : ℕ) : ℝ := sN n
def b (n : ℕ) : ℝ := 2 * s n / (s n + 2)
def r (n : ℕ) : ℝ := 2 * s n / (s n - 2)
def dim (n : ℕ) : ℕ := 2 ^ (sN n * sN n)
def bp (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (b n)
def rp (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (r n)

theorem s_ge (n : ℕ) : 3 ≤ s n := by unfold s sN; push_cast; linarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg n]
theorem s_pos (n : ℕ) : 0 < s n := lt_of_lt_of_le (by norm_num) (s_ge n)
theorem b_gt (n : ℕ) : 1 < b n := by
  unfold b
  rw [lt_div_iff₀ (by linarith [s_ge n])]
  linarith [s_ge n]
theorem b_lt (n : ℕ) : b n < 2 := by
  unfold b
  rw [div_lt_iff₀ (by linarith [s_ge n])]
  linarith
theorem r_gt (n : ℕ) : 2 < r n := by
  unfold r
  rw [lt_div_iff₀ (by linarith [s_ge n])]
  linarith

theorem b_inv (n : ℕ) : (b n)⁻¹ = (2:ℝ)⁻¹ + (s n)⁻¹ := by
  unfold b
  field_simp [(s_pos n).ne', show s n + 2 ≠ 0 by linarith [s_ge n]]


theorem r_inv (n : ℕ) : (r n)⁻¹ = (2:ℝ)⁻¹ - (s n)⁻¹ := by
  unfold r
  field_simp [(s_pos n).ne', show s n - 2 ≠ 0 by linarith [s_ge n]]


theorem b_conj (n : ℕ) : (b n).HolderConjugate (r n) := by
  refine ⟨?_,by linarith [b_gt n],by linarith [r_gt n]⟩
  rw [b_inv,r_inv]
  ring

theorem s_triple (n : ℕ) : (s n).HolderTriple 2 (b n) := by
  refine ⟨?_,s_pos n,by norm_num⟩
  rw [b_inv]
  ring

theorem dim_pos (n : ℕ) : 0 < dim n := by unfold dim; positivity

instance (n : ℕ) : NeZero (dim n) := ⟨(dim_pos n).ne'⟩

instance bp_ge (n : ℕ) : Fact (1 ≤ bp n) :=
  ⟨ENNReal.one_le_ofReal.mpr (b_gt n).le⟩

instance rp_ge (n : ℕ) : Fact (1 ≤ rp n) :=
  ⟨ENNReal.one_le_ofReal.mpr (by linarith [r_gt n])⟩

theorem bp_real (n : ℕ) : (bp n).toReal = b n :=
  ENNReal.toReal_ofReal (by linarith [b_gt n])

theorem rp_real (n : ℕ) : (rp n).toReal = r n :=
  ENNReal.toReal_ofReal (by linarith [r_gt n])

abbrev Block (n : ℕ) := PiLp (bp n) (fun _ : Fin (dim n) => ℝ)
abbrev RBlock (n : ℕ) := PiLp (rp n) (fun _ : Fin (dim n) => ℝ)
abbrev HBlock (n : ℕ) := EuclideanSpace ℝ (Fin (dim n))

abbrev X := lp Block 2
abbrev Y := lp RBlock 2
abbrev H := lp HBlock 2

theorem pi_norm_rpow {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 0 < p.toReal)
    (x : PiLp p (fun _ : ι => ℝ)) :
    ‖x‖ ^ p.toReal = ∑ j, |x j| ^ p.toReal := by
  rw [PiLp.norm_eq_sum hp, ← Real.rpow_mul (by positivity)]
  have he : 1 / p.toReal * p.toReal = 1 := by field_simp [hp.ne']
  rw [he,Real.rpow_one]
  simp [Real.norm_eq_abs]

theorem block_pow (n : ℕ) (x : Block n) : ‖x‖ ^ b n = ∑ j, |x j| ^ b n := by
  have H := pi_norm_rpow (p := bp n) (by rw [bp_real]; linarith [b_gt n]) x
  rwa [bp_real] at H

theorem rblock_pow (n : ℕ) (x : RBlock n) : ‖x‖ ^ r n = ∑ j, |x j| ^ r n := by
  have H := pi_norm_rpow (p := rp n) (by rw [rp_real]; linarith [r_gt n]) x
  rwa [rp_real] at H

theorem hblock_sq (n : ℕ) (x : HBlock n) : ‖x‖ ^ 2 = ∑ j, |x j| ^ 2 := by
  simpa using pi_norm_rpow (p := 2) (by norm_num) x

theorem lp_two_sq {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (x : lp E 2) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

theorem lp_two_summable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (x : lp E 2) :
    Summable (fun i => ‖x i‖ ^ 2) := by
  simpa using (lp.memℓp x).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)

def mkTwo {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (x : ∀ i, E i) (h : Summable (fun i => ‖x i‖ ^ 2)) : lp E 2 :=
  ⟨x,memℓp_gen (by simpa using h)⟩

@[simp] theorem mkTwo_apply {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (x : ∀ i, E i) (h : Summable (fun i => ‖x i‖ ^ 2)) (i : ι) : mkTwo x h i = x i := rfl

theorem dim_scale (n : ℕ) : (dim n : ℝ) ^ (s n)⁻¹ = (2:ℝ) ^ sN n := by
  unfold dim s
  rw [Nat.cast_pow]
  change ((2:ℝ) ^ (sN n * sN n)) ^ ((sN n : ℝ)⁻¹) = (2:ℝ) ^ sN n
  rw [← Real.rpow_natCast (2:ℝ) (sN n * sN n), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he : ((sN n * sN n : ℕ) : ℝ) * ((sN n:ℝ)⁻¹) = sN n := by
    push_cast
    have H : (sN n : ℝ) ≠ 0 := (s_pos n).ne'
    field_simp [H]
  rw [he,Real.rpow_natCast]

end Sofi
