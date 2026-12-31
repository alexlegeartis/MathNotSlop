import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Convex.Slope

namespace ST
open Set Filter
open scoped Topology
noncomputable section

def N (n : ℕ) : ℝ := (n:ℝ)+1

theorem N_pos (n : ℕ) : 0<N n := by unfold N; positivity

theorem N_one_le (n : ℕ) : 1≤N n := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) n]

/-- The real zeta Dirichlet series, on the needed domain s>1. -/
def zterm (s : ℝ) (n : ℕ) : ℝ := (N n)^(-s)
def zeta (s : ℝ) : ℝ := ∑' n, zterm s n

theorem zterm_pos (s : ℝ) (n : ℕ) : 0<zterm s n := Real.rpow_pos_of_pos (N_pos n) _
theorem zterm_summable {s : ℝ} (hs : 1<s) : Summable (zterm s) := by
  have hb : -s < -1 := by linarith
  have ht := (Real.summable_nat_rpow.mpr hb)
  change Summable (fun n : ℕ => ((n:ℝ)+1)^(-s))
  simpa [Nat.cast_add] using (summable_nat_add_iff 1).2 ht

theorem zeta_pos {s : ℝ} (hs : 1<s) : 0<zeta s := by
  unfold zeta
  exact (zterm_summable hs).tsum_pos (fun n => (zterm_pos s n).le) 0 (zterm_pos s 0)

/-- Same series as Sν(r), using x=r² as the independent parameter. -/
def term (ν x : ℝ) (n : ℕ) : ℝ := 2*N n*(N n^2+x)^(-ν)
def M (ν x : ℝ) : ℝ := ∑' n, term ν x n
def S (ν r : ℝ) : ℝ := M ν (r^2)
def F (x : ℝ) : ℝ := M 2 x

theorem term_pos {ν x : ℝ} (hx : 0≤x) (n : ℕ) : 0<term ν x n := by
  unfold term
  exact mul_pos (mul_pos (by norm_num) (N_pos n)) (Real.rpow_pos_of_pos (by nlinarith [N_pos n]) _)

theorem term_zero (ν : ℝ) (n : ℕ) : term ν 0 n = 2*zterm (2*ν-1) n := by
  unfold term zterm
  rw [add_zero,← Real.rpow_natCast,← Real.rpow_mul (N_pos n).le]
  push_cast
  rw [show -(2*ν-1)=1+2*(-ν) by ring,Real.rpow_add (N_pos n),Real.rpow_one]
  ring

theorem term_le_zero {ν x : ℝ} (hν : 0<ν) (hx : 0≤x) (n : ℕ) :
    term ν x n≤term ν 0 n := by
  unfold term
  apply mul_le_mul_of_nonneg_left _ (by positivity [N_pos n])
  apply Real.rpow_le_rpow_of_nonpos
  · positivity [N_pos n]
  · linarith
  · linarith

theorem term_summable {ν x : ℝ} (hν : 1<ν) (hx : 0≤x) : Summable (term ν x) := by
  apply Summable.of_nonneg_of_le (fun n => (term_pos hx n).le) (term_le_zero (by linarith) hx)
  rw [show term ν 0 = (fun n=>2*zterm (2*ν-1) n) from funext (term_zero ν)]
  exact (zterm_summable (show 1<2*ν-1 by linarith)).mul_left 2

theorem M_pos {ν x : ℝ} (hν : 1<ν) (hx : 0≤x) : 0<M ν x := by
  unfold M
  exact (term_summable hν hx).tsum_pos (fun n => (term_pos hx n).le) 0 (term_pos hx 0)

theorem M_zero {ν : ℝ} (hν : 1<ν) : M ν 0=2*zeta (2*ν-1) := by
  unfold M zeta
  simp_rw [term_zero]
  rw [tsum_mul_left]

theorem term_strict_anti {ν x y : ℝ} (hν : 0<ν) (hx : 0≤x) (hxy : x<y) (n : ℕ) :
    term ν y n<term ν x n := by
  unfold term
  apply mul_lt_mul_of_pos_left _ (by positivity [N_pos n])
  apply Real.rpow_lt_rpow_of_neg
  · positivity [N_pos n]
  · linarith
  · linarith

theorem M_strict_anti {ν x y : ℝ} (hν : 1<ν) (hx : 0≤x) (hxy : x<y) :
    M ν y < M ν x := by
  unfold M
  exact Summable.tsum_lt_tsum (fun n => (term_strict_anti (by linarith) hx hxy n).le)
    (term_strict_anti (by linarith) hx hxy 0)
    (term_summable hν (hx.trans hxy.le)) (term_summable hν hx)

theorem F_pos {x : ℝ} (hx : 0≤x) : 0<F x := M_pos (by norm_num) hx
theorem F_strict_anti {x y : ℝ} (hx : 0≤x) (hxy : x<y) : F y<F x := M_strict_anti (by norm_num) hx hxy
theorem F_zero : F 0=2*zeta 3 := by unfold F; convert M_zero (ν:=2) (by norm_num) using 2; norm_num

/-- Exact heat kernel of the pinned note. -/
def kterm (t : ℝ) (n : ℕ) : ℝ := N n*Real.exp (-(N n)^2*t)
def A (t : ℝ) : ℝ := 2*t*(∑' n, kterm t n)

theorem kterm_pos (t : ℝ) (n : ℕ) : 0<kterm t n :=
  mul_pos (N_pos n) (Real.exp_pos _)

theorem kterm_summable {t : ℝ} (ht : 0<t) : Summable (kterm t) := by
  let r := Real.exp (-t)
  have hr : ‖r‖<1 := by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun n : ℕ => (n:ℝ)*r^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 hr
  apply Summable.of_nonneg_of_le (fun n => (kterm_pos t n).le) _ ((summable_nat_add_iff 1).2 hs)
  intro n
  unfold kterm
  rw [Nat.cast_add,Nat.cast_one]
  change N n*Real.exp (-(N n)^2*t)≤N n*r^(n+1)
  apply mul_le_mul_of_nonneg_left _ (N_pos n).le
  rw [show r^(n+1)=Real.exp (-(N n)*t) by
     dsimp [r,N]; rw [← Real.exp_nat_mul]; push_cast; congr 1; ring]
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg (mul_nonneg (N_pos n).le (sub_nonneg.mpr (N_one_le n))) ht.le
  nlinarith

theorem A_pos {t : ℝ} (ht : 0<t) : 0<A t := by
  unfold A
  exact mul_pos (mul_pos (by norm_num) ht)
    ((kterm_summable ht).tsum_pos (fun n => (kterm_pos t n).le) 0 (kterm_pos t 0))

def ratio (μ x : ℝ) : ℝ := (Real.Gamma (1+μ))^2 * M (1+μ) x / (2*(F x)^μ)
def leftRatio (μ : ℝ) : ℝ := (Real.Gamma (1+μ))^2*zeta (1+2*μ)/(2*zeta 3)^μ
def rightRatio (μ : ℝ) : ℝ := (Real.Gamma (1+μ))^2/(2*μ)

theorem ratio_pos {μ x : ℝ} (hμ : 0<μ) (hx : 0≤x) : 0<ratio μ x := by
  unfold ratio
  exact div_pos (mul_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))) (M_pos (by linarith) hx))
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (F_pos hx) _))

theorem ratio_zero {μ : ℝ} (hμ : 0<μ) : ratio μ 0=leftRatio μ := by
  unfold ratio leftRatio
  rw [M_zero (by linarith),F_zero,show 2*(1+μ)-1=1+2*μ by ring]
  ring

theorem ratio_one {x : ℝ} (hx : 0≤x) : ratio 1 x=1/2 := by
  unfold ratio F
  norm_num [Real.Gamma_two]
  field_simp [(M_pos (ν:=2) (by norm_num) hx).ne']

end
end ST
