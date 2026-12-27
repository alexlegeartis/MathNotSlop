module

public import Weiss.Resolvent

/-!
# Hypotheses in Conjecture 5.3

The full bounded spectral calculus is an algebra homomorphism on bounded
sequences, specified on the complete coordinate basis. Restriction to bounded
holomorphic functions gives the contractive H-infinity calculus. The sectorial
resolvent estimate is proved for all positive angles.
-/

@[expose] public section
noncomputable section
open scoped lp ENNReal InnerProductSpace
open InnerProductSpace

namespace Weiss

abbrev Symbols := lp (fun _ : ℕ => ℂ) ∞

def calculus : Symbols →ₐ[ℂ] (HC →L[ℂ] HC) where
  toFun d := diag (fun i => d i) (C := ‖d‖) (lp.norm_apply_le_norm ENNReal.top_ne_zero d)
  map_zero' := by ext x i; change 0 * x i = 0; simp
  map_one' := by ext x i; change 1 * x i = x i; simp
  map_add' c d := by ext x i; change (c i + d i) * x i = c i * x i + d i * x i; ring
  map_mul' c d := by ext x i; change (c i * d i) * x i = c i * (d i * x i); ring
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext x i
    change (r * 1) * x i = r * x i
    ring

lemma calc_apply (d : Symbols) (x : HC) (i : ℕ) : calculus d x i = d i * x i := rfl

lemma calc_bound (d : Symbols) : ‖calculus d‖ ≤ ‖d‖ :=
  diag_bound _ (lp.norm_apply_le_norm ENNReal.top_ne_zero d)

def sector (θ : ℝ) := {z : ℂ | z ≠ 0 ∧ |z.arg| < θ}

lemma positive_ray {θ : ℝ} (hθ : 0 < θ) (i : ℕ) : (a i : ℂ) ∈ sector θ :=
  ⟨Complex.ofReal_ne_zero.mpr (a_pos i).ne', by
    rw [Complex.arg_ofReal_of_nonneg (a_pos i).le, abs_zero]; exact hθ⟩

theorem spectral_calculus (f : ℂ → ℂ) (C : ℝ) (hf : ∀ i, ‖f (a i)‖ ≤ C) :
    ∃ d : Symbols, (∀ i, d i = f (a i)) ∧ ‖calculus d‖ ≤ C := by
  let d : Symbols := ⟨fun i => f (a i), memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; exact hf i⟩⟩
  exact ⟨d, fun _ => rfl, (calc_bound d).trans
    (lp.norm_le_of_forall_le ((norm_nonneg _).trans (hf 0)) hf)⟩

theorem coordinate_symbol : ∃ d : Symbols, (∀ i, d i = a i) ∧ calculus d = LC := by
  obtain ⟨d, hd, _⟩ := spectral_calculus id 1 (fun i => by
    simpa [Real.norm_of_nonneg (a_pos i).le] using a_le i)
  refine ⟨d, hd, ?_⟩
  ext x i
  rw [calc_apply, hd]; rfl

theorem holomorphic_bound (θ : ℝ) (hθ : 0 < θ) (f : ℂ → ℂ)
    (_hf : DifferentiableOn ℂ f (sector θ)) (C : ℝ) (hb : ∀ z ∈ sector θ, ‖f z‖ ≤ C) :
    ∃ d : Symbols, (∀ i, d i = f (a i)) ∧ ‖calculus d‖ ≤ C :=
  spectral_calculus f C (fun i => hb _ (positive_ray hθ i))

def SectorialZero (D : HC →L[ℂ] HC) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < Real.pi → ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, z ≠ 0 → θ ≤ |z.arg| → ∃ R : HC →L[ℂ] HC,
      (z • ContinuousLinearMap.id ℂ HC - D) ∘L R = ContinuousLinearMap.id ℂ HC ∧
      R ∘L (z • ContinuousLinearMap.id ℂ HC - D) = ContinuousLinearMap.id ℂ HC ∧ ‖z • R‖ ≤ C

lemma sector_estimate {φ : ℝ} (hφ : 0 < φ) (hp : φ ≤ Real.pi / 2)
    (z : ℂ) (hz : z ≠ 0) (ha : φ ≤ |z.arg|) (i : ℕ) :
    Real.sqrt (1-Real.cos φ) * ‖z‖ ≤ ‖z - (a i : ℂ)‖ := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hφ.le (Complex.abs_arg_le_pi z) ha
  rw [Real.cos_abs, Complex.cos_arg hz, div_le_iff₀ (norm_pos_iff.mpr hz)] at hcos
  have hc := Real.cos_nonneg_of_mem_Icc (x := φ) ⟨by linarith, hp⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (Real.cos_le_one _)), Complex.sq_norm (z - _),
    Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_ofReal,
    Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith only [mul_nonneg hc (sq_nonneg (‖z‖ - a i)),
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one φ)) (sq_nonneg (a i)),
    mul_le_mul_of_nonneg_right hcos (a_pos i).le]

theorem sectorial : SectorialZero LC := by
  intro θ hθ hπ
  let φ := min θ (Real.pi/2)
  have hp : 0 < φ := lt_min hθ (by positivity)
  have hl : φ ≤ Real.pi/2 := min_le_right ..
  let c := Real.sqrt (1 - Real.cos φ)
  have hc : 0 < c := by
    apply Real.sqrt_pos.2
    rw [sub_pos, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hp
  refine ⟨c⁻¹, by positivity, ?_⟩
  intro z hz ha
  have h := sector_estimate hp hl z hz ((min_le_left _ _).trans ha)
  have hz' := norm_pos_iff.mpr hz
  have hn (i) : z - (a i : ℂ) ≠ 0 :=
    norm_pos_iff.mp ((mul_pos hc hz').trans_le (h i))
  let d := fun i => (z - (a i : ℂ))⁻¹
  have hd (i) : ‖d i‖ ≤ (c * ‖z‖)⁻¹ := by
    unfold d
    rw [norm_inv, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (mul_pos hc hz') (h i)
  refine ⟨diag d hd, ?_, ?_, ?_⟩
  · ext x i
    simp [LC, d, smul_eq_mul]
    field_simp [hn i]
  · ext x i
    simp [LC, d, smul_eq_mul]
    field_simp [hn i]
  · rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (diag_bound d hd) (norm_nonneg z)).trans_eq ?_
    field_simp

/-! The cotype-2 inequality holds with equality. -/

def sign (b : Bool) : ℝ := if b then 1 else -1

lemma signs {n : ℕ} (i j : Fin n) :
    ∑ ω : Fin n → Bool, sign (ω i) * sign (ω j) =
      if i = j then (Fintype.card (Fin n → Bool) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    have he (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
    simp [he]
  rw [ite_eq_right hij]
  let e : Equiv.Perm (Fin n → Bool) :=
    Equiv.piCongrRight (fun k => if k = i then Equiv.swap true false else Equiv.refl Bool)
  let f := fun ω : Fin n → Bool => sign (ω i) * sign (ω j)
  have he (ω) : f (e ω) = -f ω := by
    have h1 : sign ((e ω) i) = -sign (ω i) := by
      simp [e]
      cases ω i <;> norm_num [sign]
    have h2 : (e ω) j = ω j := by simp [e, Ne.symm hij]
    simp only [f, h1, h2, neg_mul]
  have hh := Equiv.sum_comp e f
  simp only [he, Finset.sum_neg_distrib] at hh
  change ∑ ω, f ω = 0
  linarith

theorem cotype_two (n : ℕ) (x : Fin n → H) :
    ∑ ω : Fin n → Bool, ‖∑ i, sign (ω i) • x i‖^2 =
      (Fintype.card (Fin n → Bool) : ℝ) * ∑ i, ‖x i‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, signs, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

end Weiss
