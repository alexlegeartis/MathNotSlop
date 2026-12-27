import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alessandrini, Problem 3.1 (2020), pp. 592–593

We work in the plane. The Lipschitz estimate uses Euclidean and Frobenius norms.
We use maximum norms on points and matrices for the finite-order bounds.
The surface is the open horizontal segment, given both as a graph and as a full
regular level set. See `counterexample` and `counterexample_small` below.
-/

noncomputable section

namespace Alessandrini

open Set Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise NNReal

abbrev Point := ℝ × ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ

def Ω : Set Point := Ioo (-1) 1 ×ˢ Ioo (-1) 1
def S : Set Point := Ioo (-1) 1 ×ˢ {0}
def patch : Set Point := S ∩ {p | p.1 < 0}

/-- Ordinary Cartesian derivatives in the two coordinate directions. -/
def grad (w : Point → ℝ) (p : Point) : Vec :=
  ![deriv (fun x => w (x, p.2)) p.1, deriv (fun y => w (p.1, y)) p.2]

def div (F : Point → Vec) (p : Point) : ℝ :=
  deriv (fun x => F (x, p.2) 0) p.1 + deriv (fun y => F (p.1, y) 1) p.2

/-- Equation (2), with smooth, nonconstant and everywhere noncritical solutions. -/
structure Solution (A : Point → Mat) (w : Point → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  nonconstant : ∃ p ∈ Ω, ∃ q ∈ Ω, w p ≠ w q
  regular : ∀ p ∈ Ω, grad w p ≠ 0
  equation : ∀ p ∈ Ω, div (fun q => A q *ᵥ grad w q) p = 0

/-- Equations (3) and (4) on the whole plane, with K = 2. -/
structure Coefficients (A : Point → Mat) : Prop where
  smooth : ContDiff ℝ ∞ A
  symmetric : ∀ p, (A p).IsSymm
  elliptic : ∀ p (ξ : Vec),
    (ξ ⬝ᵥ ξ) / 2 ≤ (A p *ᵥ ξ) ⬝ᵥ ξ ∧ (A p *ᵥ ξ) ⬝ᵥ ξ ≤ 2 * (ξ ⬝ᵥ ξ)
  lipschitz : ∃ E : ℝ, 0 < E ∧ ∀ p q : Point,
    √(∑ i, ∑ j, ((A p - A q) i j) ^ 2) ≤ E * √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The graph of the zero function over an open interval is a smooth curve.
The equality with the full zero set and regularity of u also certify this directly. -/
structure Counterexample (A : Point → Mat) (u v : Point → ℝ) : Prop where
  domain_open : IsOpen Ω
  domain_connected : IsConnected Ω
  coeff : Coefficients A
  first : Solution A u
  second : Solution A v
  connected : IsConnected S
  level : S = {p ∈ Ω | u p = 0}
  regular_level : ∀ p ∈ S, Function.Surjective (fderiv ℝ u p)
  relatively_open : IsOpen ((Subtype.val : S → Point) ⁻¹' patch)
  nonempty : patch.Nonempty
  proper : patch ⊂ S
  vanishes : ∀ p ∈ patch, v p = 0
  fails : ∃ p ∈ S, v p ≠ 0

/-! ## A compactly supported perturbation -/

def cutoff : ContDiffBump (0 : Point) := ⟨1, 2, by norm_num, by norm_num⟩

private theorem cutoff_one {p : Point} (hp : p ∈ Ω) : cutoff p = 1 := by
  apply cutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le (abs_lt.mpr hp.1).le (abs_lt.mpr hp.2).le

def g := expNegInvGlue
def d₂ := deriv (deriv g)
def d₃ := deriv d₂

private theorem smooth_g : ContDiff ℝ ∞ g := expNegInvGlue.contDiff
private theorem smooth_g' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp smooth_g).2
private theorem smooth_d₂ : ContDiff ℝ ∞ d₂ := (contDiff_infty_iff_deriv.mp smooth_g').2
private theorem smooth_d₃ : ContDiff ℝ ∞ d₃ := (contDiff_infty_iff_deriv.mp smooth_d₂).2

def B (p : Point) : Mat :=
  cutoff p • ((-d₂ p.1) • (!![0, 1; 1, 0] : Mat) + (p.2 * d₃ p.1) • (!![0, 0; 0, 1] : Mat))

def A (ε : ℝ) (p : Point) : Mat := 1 + ε • B p

private theorem smooth_B : ContDiff ℝ ∞ B :=
  cutoff.contDiff.smul
    (((smooth_d₂.comp contDiff_fst).neg.smul contDiff_const).add
      ((contDiff_snd.mul (smooth_d₃.comp contDiff_fst)).smul contDiff_const))

private theorem compact_B : HasCompactSupport B :=
  cutoff.hasCompactSupport.smul_right

private theorem symmetric_A (ε : ℝ) (p : Point) : (A ε p).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The cutoff drops out locally, before taking derivatives. -/
private theorem local_A (ε : ℝ) {p : Point} (hp : p ∈ Ω) :
    A ε p = !![1, -ε * d₂ p.1; -ε * d₂ p.1, 1 + ε * p.2 * d₃ p.1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, B, cutoff_one hp]
  ring

private theorem ellipticity (D : Mat) (hD : ‖D‖ ≤ 1 / 4) (ξ : Vec) :
    (ξ ⬝ᵥ ξ) / 2 ≤ ((1 + D) *ᵥ ξ) ⬝ᵥ ξ ∧ ((1 + D) *ᵥ ξ) ⬝ᵥ ξ ≤ 2 * (ξ ⬝ᵥ ξ) := by
  have entry (i j : Fin 2) : |D i j| ≤ 1 / 4 :=
    (D.norm_entry_le_entrywise_sup_norm (i := i) (j := j)).trans hD
  have row (i : Fin 2) : |(D *ᵥ ξ) i| ≤ (|ξ 0| + |ξ 1|) / 4 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul_of_nonneg_right (entry i 0) (abs_nonneg (ξ 0)),
      mul_le_mul_of_nonneg_right (entry i 1) (abs_nonneg (ξ 1))]
  have bound : |(D *ᵥ ξ) ⬝ᵥ ξ| ≤ (ξ ⬝ᵥ ξ) / 2 := by
    simp only [dotProduct, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right (row 0) (abs_nonneg (ξ 0)),
      mul_le_mul_of_nonneg_right (row 1) (abs_nonneg (ξ 1)),
      sq_nonneg (|ξ 0| - |ξ 1|), sq_abs (ξ 0), sq_abs (ξ 1)]
  rw [add_mulVec, one_mulVec, add_dotProduct]
  constructor <;> linarith [(abs_le.mp bound).1, (abs_le.mp bound).2, abs_nonneg ((D *ᵥ ξ) ⬝ᵥ ξ)]

/-- Convert the maximum-norm estimate supplied by compact support to (4). -/
private theorem lipschitz_euclidean {a : Point → Mat} {C : ℝ≥0} (h : LipschitzWith C a) :
    ∃ E : ℝ, 0 < E ∧ ∀ p q : Point,
      √(∑ i, ∑ j, ((a p - a q) i j) ^ 2) ≤ E * √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  refine ⟨2 * (C + 1 : ℝ≥0), by positivity, fun p q => ?_⟩
  have hpq : dist p q ≤ √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
    rw [dist_eq_norm, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)))
      (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)))
  have bound := (h.weaken (le_add_of_nonneg_right zero_le_one)).dist_le_mul p q
  rw [dist_eq_norm (a p) (a q)] at bound
  have entry (i j : Fin 2) :
      ((a p - a q) i j) ^ 2 ≤ ‖a p - a q‖ ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    exact (a p - a q).norm_entry_le_entrywise_sup_norm
  calc
    _ ≤ 2 * ‖a p - a q‖ := by
      rw [Real.sqrt_le_left (by positivity), Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [entry 0 0, entry 0 1, entry 1 0, entry 1 1]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound.trans
        (mul_le_mul_of_nonneg_left hpq (by positivity))) (by norm_num)

private theorem coefficients (ε : ℝ) (h : ∀ p, ‖ε • B p‖ ≤ 1 / 4) : Coefficients (A ε) := by
  have hd : ContDiff ℝ ∞ (fun p => ε • B p) := smooth_B.const_smul ε
  have hc : HasCompactSupport (fun p => ε • B p) :=
    compact_B.smul_left (f := fun _ => ε)
  refine ⟨contDiff_const.add hd, symmetric_A ε, fun p => ellipticity _ (h p), ?_⟩
  obtain ⟨C, hC⟩ := hd.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine lipschitz_euclidean (C := C) (LipschitzWith.of_dist_le_mul fun p q => ?_)
  unfold A
  rw [dist_add_left]
  exact hC.dist_le_mul p q

/-- One scale controls all derivatives up to any prescribed order. -/
private theorem small_scale (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j ≤ k, ∀ p, ‖iteratedFDeriv ℝ j (ε • B) p‖ < δ := by
  have smooth (j : ℕ) : ContDiff ℝ j B :=
    smooth_B.of_le (by exact_mod_cast (le_top (a := (j : ℕ∞))))
  have bounds (j : ℕ) : ∃ M : ℝ, ∀ p, ‖iteratedFDeriv ℝ j B p‖ ≤ M :=
    (compact_B.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
      (smooth j).continuous_iteratedFDeriv'
  choose M hM using bounds
  obtain ⟨C, hC⟩ := ((finite_Iic k).image M).bddAbove
  obtain ⟨R, hR⟩ := exists_gt (max C 0)
  have hpos : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
  refine ⟨δ / R, div_pos hδ hpos, fun j hj p => ?_⟩
  have hlt : ‖iteratedFDeriv ℝ j B p‖ < R :=
    lt_of_le_of_lt ((hM j p).trans ((hC (mem_image_of_mem M hj)).trans (le_max_left _ _))) hR
  rw [iteratedFDeriv_const_smul_apply (smooth j).contDiffAt,
    norm_smul, Real.norm_of_nonneg (div_pos hδ hpos).le]
  exact (mul_lt_mul_of_pos_left hlt (div_pos hδ hpos)).trans_eq (div_mul_cancel₀ δ hpos.ne')

/-! ## Two solutions in a single calculation -/

/-- The choices (m,b) = (0,1), (1,2) give u and v respectively. -/
def w (ε m b : ℝ) (p : Point) := (m * p.1 + b) * p.2 + 2 * m * ε * g p.1

theorem grad_w (ε m b x y : ℝ) :
    grad (w ε m b) (x,y) = ![m * y + 2 * m * ε * deriv g x, m * x + b] := by
  have hg := (smooth_g.differentiable (by simp) x).hasDerivAt
  have hx := ((((hasDerivAt_id' x).const_mul m).add_const b).mul_const y).add
    (hg.const_mul (2 * m * ε))
  have hy := ((hasDerivAt_id' y).const_mul (m * x + b)).add_const (2 * m * ε * g x)
  simp only [mul_one] at hx hy
  unfold grad
  exact congrArg₂ (fun a b : ℝ => ![a,b]) hx.deriv hy.deriv

private theorem open_Ω : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo

theorem equation_w (ε m b : ℝ) (p : Point) (hp : p ∈ Ω) :
    div (fun q => A ε q *ᵥ grad (w ε m b) q) p = 0 := by
  rcases p with ⟨x,y⟩
  have hd : HasDerivAt d₂ (d₃ x) x := (smooth_d₂.differentiable (by simp) x).hasDerivAt
  have hg : HasDerivAt (deriv g) (d₂ x) x := (smooth_g'.differentiable (by simp) x).hasDerivAt
  -- Differentiate the first flux component horizontally and the second vertically.
  have dx := ((hg.const_mul (2 * m * ε)).const_add (m * y)).add
    ((hd.const_mul (-ε)).mul (((hasDerivAt_id' x).const_mul m).add_const b))
  have dy := ((((hasDerivAt_id' y).const_mul m).add_const (2 * m * ε * deriv g x)).const_mul
    (-ε * d₂ x)).add
    (((((hasDerivAt_id' y).const_mul ε).mul_const (d₃ x)).const_add 1).mul_const (m * x + b))
  unfold div
  dsimp only
  rw [(dx.congr_of_eventuallyEq ?_).deriv, (dy.congr_of_eventuallyEq ?_).deriv]
  · ring
  · filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2] with t ht
    rw [local_A ε (show (x,t) ∈ Ω from ⟨hp.1, ht⟩), grad_w]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  · filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with t ht
    rw [local_A ε (show (t,y) ∈ Ω from ⟨ht, hp.2⟩), grad_w]
    simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem solution_w (ε m b : ℝ) (h : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < m * x + b) :
    Solution (A ε) (w ε m b) := by
  refine ⟨?_, ?_, ?_, equation_w ε m b⟩
  · exact (((contDiff_const.mul contDiff_fst).add contDiff_const).mul contDiff_snd).add
      (contDiff_const.mul (smooth_g.comp contDiff_fst))
  · refine ⟨(0,0), by norm_num [Ω], (0, 1 / 2), by norm_num [Ω], ?_⟩
    have hb := h 0 (by norm_num)
    simp only [w, mul_zero, zero_add, ne_eq]
    linarith
  · rintro ⟨x,y⟩ hp heq
    rw [grad_w] at heq
    exact (h x hp.1).ne' (congrFun heq 1)

/-! ## The full level set and a proper open patch -/

theorem example_of_scale {ε : ℝ} (hε : 0 < ε) (h : ∀ p, ‖ε • B p‖ ≤ 1 / 4) :
    Counterexample (A ε) (w ε 0 1) (w ε 1 2) := by
  have connected : IsConnected (Ioo (-1 : ℝ) 1) := isConnected_Ioo (by norm_num)
  have hu : w ε 0 1 = Prod.snd := by funext p; simp [w]
  refine ⟨open_Ω, connected.prod connected, coefficients ε h, solution_w ε 0 1 (by simp),
    solution_w ε 1 2 (fun x hx => by linarith [hx.1]), connected.prod isConnected_singleton,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨x,y⟩
    simp [S, Ω, hu]
    aesop
  · intro p _ t
    rw [hu, fderiv_snd]
    exact ⟨(0,t), rfl⟩
  · have heq : (Subtype.val : S → Point) ⁻¹' patch = {p : S | p.val.1 < 0} := by
      ext p
      exact and_iff_right p.property
    rw [heq]
    exact isOpen_lt continuous_subtype_val.fst continuous_const
  · exact ⟨(-1 / 2,0), by norm_num [patch, S]⟩
  · exact (ssubset_iff_of_subset inter_subset_left).mpr
      ⟨(1 / 2,0), by norm_num [S], by norm_num [patch]⟩
  · rintro ⟨x,y⟩ ⟨⟨_, hy⟩, hx⟩
    change y = 0 at hy
    change x < 0 at hx
    simp [w, hy, g, expNegInvGlue.zero_of_nonpos hx.le]
  · refine ⟨(1 / 2,0), by norm_num [S], ?_⟩
    have hpos : 0 < g (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
    simp only [w, mul_zero, zero_add]
    exact (by positivity : 0 < 2 * (1 : ℝ) * ε * g (1 / 2)).ne'

/-- The perturbation is compactly supported and can be made arbitrarily
small in every derivative through order k, globally. -/
theorem counterexample_small (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a : Point → Mat) (u v : Point → ℝ), Counterexample a u v ∧
      HasCompactSupport (fun p => a p - 1) ∧
      ∀ j ≤ k, ∀ p, ‖iteratedFDeriv ℝ j (fun q => a q - 1) p‖ < δ := by
  obtain ⟨ε, hε, h⟩ := small_scale k (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 4))
  have hsmall (p : Point) : ‖ε • B p‖ ≤ 1 / 4 := by
    have h₀ := h 0 (Nat.zero_le _) p
    rw [norm_iteratedFDeriv_zero] at h₀
    exact (lt_min_iff.mp h₀).2.le
  refine ⟨A ε, w ε 0 1, w ε 1 2, example_of_scale hε hsmall, ?_⟩
  rw [show (fun p => A ε p - 1) = ε • B by funext p; simp [A]]
  exact ⟨compact_B.smul_left (f := fun _ => ε), fun j hj p => (lt_min_iff.mp (h j hj p)).1⟩

/-- Negative answer to Problem 3.1 in dimension two. No hypotheses. -/
theorem counterexample :
    ∃ (a : Point → Mat) (u v : Point → ℝ), Counterexample a u v := by
  obtain ⟨a, u, v, h, _⟩ := counterexample_small 0 zero_lt_one
  exact ⟨a, u, v, h⟩

#print axioms counterexample
#print axioms counterexample_small

end Alessandrini
