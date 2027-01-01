import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

open Set Filter Topology
namespace GuoQi
set_option backward.isDefEq.respectTransparency false
noncomputable section

def term (p n : ℕ) (x : ℝ) : ℝ := (((n:ℝ)+x)^p)⁻¹

def S (p : ℕ) (x : ℝ) : ℝ := ∑' n : ℕ, term p n x

def R (p : ℕ) (x : ℝ) : ℝ := S p (x+1)

lemma term_pos (p n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < term p n x := by
  unfold term
  positivity

lemma term_mono (p n : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    term p n y ≤ term p n x := by
  unfold term
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) p

lemma term_sum {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    Summable (fun n => term p n x) := by
  apply (summable_nat_add_iff 1).1
  apply Summable.of_nonneg_of_le (fun n => (term_pos p (n+1) hx).le) ?_
    ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr hp))
  intro n
  unfold term
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) p

lemma S_pos {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) : 0 < S p x := by
  exact lt_of_lt_of_le (term_pos p 0 hx) ((term_sum hp hx).le_tsum 0 fun n _ => (term_pos p n hx).le)

lemma S_mono {p : ℕ} (hp : 1 < p) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : S p y ≤ S p x := by
  exact (term_sum hp (hx.trans_le hxy)).tsum_le_tsum (fun n => term_mono p n hx hxy) (term_sum hp hx)

lemma dTerm (p n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (term p n) (-(p:ℝ)*term (p+1) n x) x := by
  have hn : (0:ℝ) < (n:ℝ)+x := by positivity
  have H := (((hasDerivAt_id x).const_add (n:ℝ)).pow p).inv (pow_ne_zero _ hn.ne')
  have E : -(↑p * ((n:ℝ)+x) ^ (p - 1) * 1) / (((n:ℝ)+x) ^ p) ^ 2 = -(p:ℝ)*term (p+1) n x := by
    unfold term
    cases p with
    | zero => norm_num
    | succ p =>
      push_cast
      simp only [Nat.succ_sub_one, pow_succ]
      field_simp [hn.ne'] <;> ring
  have H' : HasDerivAt (term p n) (-(↑p * ((n:ℝ)+x) ^ (p-1) * 1) / (((n:ℝ)+x)^p)^2) x := H
  rwa [E] at H'

lemma dS {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (S p) (-(p:ℝ)*S (p+1) x) x := by
  have hq : 1 < p+1 := by omega
  have hx2 : 0 < x/2 := by positivity
  have sh := (term_sum hq hx2).mul_left (p:ℝ)
  have A : HasDerivAt (S p) (∑' n : ℕ, -(p:ℝ)*term (p+1) n x) x := by
    unfold S
    apply hasDerivAt_tsum_of_isPreconnected (g := term p) (g' := fun n y => -(p:ℝ)*term (p+1) n y) (t := Ioi (x/2)) sh isOpen_Ioi
      (convex_Ioi _).isPreconnected (y₀ := x)
    · intro n y hy; exact dTerm p n (hx2.trans hy)
    · intro n y hy
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (term_pos _ _ (hx2.trans hy))]
      exact mul_le_mul_of_nonneg_left (term_mono _ _ hx2 hy.le) (Nat.cast_nonneg _)
    · exact show x/2 < x by linarith
    · exact term_sum hp hx
    · exact show x/2 < x by linarith
  rw [tsum_mul_left] at A
  exact A

lemma dR {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (R p) (-(p:ℝ)*R (p+1) x) x := by
  have H := (dS hp (x := x+1) (by linarith)).comp x ((hasDerivAt_id x).add_const 1)
  simp only [mul_one,id_eq] at H
  change HasDerivAt (fun y : ℝ => S p (y+1)) (-(p:ℝ)*S (p+1) (x+1)) x
  exact H

lemma S_cont {p : ℕ} (hp : 1 < p) : ContinuousOn (S p) (Ioi 0) :=
  fun _ hx => (dS hp hx).continuousAt.continuousWithinAt

lemma R_cont {p : ℕ} (hp : 1 < p) : ContinuousOn (R p) (Ioi (-1)) :=
  fun _ hx => (dR hp hx).continuousAt.continuousWithinAt

end
end GuoQi
