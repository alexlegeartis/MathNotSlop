import Gap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open scoped BigOperators Polynomial Topology
open Filter Set MeasureTheory Polynomial
namespace Jackson
noncomputable section

/-- Literal squared weighted L² polynomial density, using actual Lebesgue
    integrals (and requiring integrability, so zero integral of a
    nonintegrable function cannot masquerade as an approximation). -/
def PolyDenseL2 (W : ℝ → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ), AEStronglyMeasurable f volume →
    Integrable (fun x => (f x*W x)^2) →
    ∀ ε : ℝ, 0<ε → ∃ P : ℝ[X],
      Integrable (fun x => ((f x-P.eval x)*W x)^2) ∧
      energy W (fun x => f x-P.eval x)<ε

/-- Classical completeness of Hermite polynomials, after rescaling the
    standard Gaussian to the density proportional to exp(-2x²).
    Lunardi--Miranda--Pallara, Infinite Dimensional Analysis (2015--16),
    Proposition 8.1.3, p92. Only the standard Gaussian weight is assumed. -/
def HermiteInput : Prop := PolyDenseL2 G

def trunc (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if |f x|≤(n:ℝ) then f x else 0

theorem trunc_meas {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (trunc f n) := by
  unfold trunc
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const) hf measurable_const

theorem trunc_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : |trunc f n x|≤(n:ℝ) := by
  unfold trunc
  split
  · assumption
  · simp
theorem trunc_error_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : |f x-trunc f n x|≤|f x| := by
  unfold trunc
  split <;> simp

theorem trunc_G_integrable {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) :
    Integrable (fun x => (trunc f n x*G x)^2) := by
  apply (G_integrable.const_mul ((n:ℝ)^2)).mono'
    (((trunc_meas hf n).mul G_smooth.continuous.measurable).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  change ‖(trunc f n x*G x)^2‖≤(n:ℝ)^2*G x^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,← sq_abs (trunc f n x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (trunc_bound f n x) 2) (sq_nonneg _)

theorem trunc_energy_tendsto {W f : ℝ → ℝ} (hW : Measurable W) (hf : Measurable f)
    (hi : Integrable (fun x => (f x*W x)^2)) :
    Tendsto (fun n : ℕ => energy W (fun x => f x-trunc f n x)) atTop (𝓝 0) := by
  let F : ℕ → ℝ → ℝ := fun n x => ((f x-trunc f n x)*W x)^2
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (((hf.sub (trunc_meas hf n)).mul hW).pow_const 2).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖≤(f x*W x)^2 := by
    filter_upwards with x
    change ‖((f x-trunc f n x)*W x)^2‖≤(f x*W x)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,mul_pow,← sq_abs (f x-trunc f n x),← sq_abs (f x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (trunc_error_bound f n x) 2) (sq_nonneg _)
  have hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 ((fun _ : ℝ => (0:ℝ)) x)) := by
    filter_upwards with x
    obtain ⟨N,hN⟩ := exists_nat_gt |f x|
    have hev : ∀ᶠ n in atTop, F n x=0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh : (N:ℝ)≤n := by exact_mod_cast hn
      simp [F,trunc,hN.le.trans hh]
    have hev' : (fun _ : ℕ => (0:ℝ)) =ᶠ[atTop] (fun n => F n x) :=
      Filter.EventuallyEq.symm hev
    exact tendsto_const_nhds.congr' hev'
  have h := tendsto_integral_of_dominated_convergence (fun x => (f x*W x)^2) hm hi hb hl
  simpa [energy,F] using h

theorem trunc_error_integrable {W f : ℝ → ℝ} (hW : Measurable W) (hf : Measurable f)
    (hi : Integrable (fun x => (f x*W x)^2)) (n : ℕ) :
    Integrable (fun x => ((f x-trunc f n x)*W x)^2) := by
  apply hi.mono' (((hf.sub (trunc_meas hf n)).mul hW).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  change ‖((f x-trunc f n x)*W x)^2‖≤(f x*W x)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,mul_pow,← sq_abs (f x-trunc f n x),← sq_abs (f x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (trunc_error_bound f n x) 2) (sq_nonneg _)

theorem density_transfer_meas (hermite : HermiteInput) {W : ℝ → ℝ}
    (hW : Measurable W) (hp : ∀ x, 0≤W x) (hb : ∀ x, W x≤G x)
    (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable (fun x => (f x*W x)^2))
    (ε : ℝ) (hε : 0<ε) :
    ∃ P : ℝ[X], Integrable (fun x => ((f x-P.eval x)*W x)^2) ∧
      energy W (fun x => f x-P.eval x)<ε := by
  have ht := trunc_energy_tendsto hW hf hi
  have hnear : ∀ᶠ n in atTop, energy W (fun x => f x-trunc f n x)<ε/4 :=
    ht.eventually_lt tendsto_const_nhds (by linarith)
  obtain ⟨n,hn⟩ := hnear.exists
  let g := trunc f n
  have hg := trunc_meas hf n
  have hgi := trunc_G_integrable hf n
  obtain ⟨P,hP,hE⟩ := hermite g hg.aestronglyMeasurable hgi (ε/4) (by linarith)
  have h1 := trunc_error_integrable hW hf hi n
  have h2 : Integrable (fun x => ((g x-P.eval x)*W x)^2) := by
    apply hP.mono' (((hg.sub P.continuous.measurable).mul hW).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    change ‖((g x-P.eval x)*W x)^2‖≤((g x-P.eval x)*G x)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp x) (hb x) 2) (sq_nonneg _)
  have hE2 : energy W (fun x => g x-P.eval x)≤energy G (fun x => g x-P.eval x) := by
    unfold energy
    apply integral_mono h2 hP
    intro x
    change ((g x-P.eval x)*W x)^2≤((g x-P.eval x)*G x)^2
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp x) (hb x) 2) (sq_nonneg _)
  let H : ℝ → ℝ := fun x => 2*((f x-g x)*W x)^2+2*((g x-P.eval x)*W x)^2
  have hH : Integrable H := (h1.const_mul 2).add (h2.const_mul 2)
  have hlo (x : ℝ) : ((f x-P.eval x)*W x)^2≤H x := by
    dsimp [H]
    nlinarith [sq_nonneg ((f x-g x)*W x-(g x-P.eval x)*W x)]
  have hfi : Integrable (fun x => ((f x-P.eval x)*W x)^2) := by
    apply hH.mono' (((hf.sub P.continuous.measurable).mul hW).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    change ‖((f x-P.eval x)*W x)^2‖≤H x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hlo x
  refine ⟨P,hfi,?_⟩
  have hh : energy W (fun x => f x-P.eval x)≤∫ x, H x := integral_mono hfi hH hlo
  have hsum : (∫ x,H x)=2*energy W (fun x => f x-g x)+2*energy W (fun x => g x-P.eval x) := by
    unfold H energy
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2),integral_const_mul,integral_const_mul]
  rw [hsum] at hh
  change energy W (fun x => f x-g x)<ε/4 at hn
  linarith

theorem density_transfer (hermite : HermiteInput) {W : ℝ → ℝ}
    (hW : Measurable W) (hp : ∀ x, 0≤W x) (hb : ∀ x, W x≤G x) : PolyDenseL2 W := by
  intro f hf hi ε hε
  let g := hf.aemeasurable.mk f
  have hg : Measurable g := hf.aemeasurable.measurable_mk
  have heq : f =ᵐ[volume] g := hf.aemeasurable.ae_eq_mk
  have hgi : Integrable (fun x => (g x*W x)^2) := hi.congr (by filter_upwards [heq] with x hx; rw [hx])
  obtain ⟨P,hP,hE⟩ := density_transfer_meas hermite hW hp hb g hg hgi ε hε
  have hh : (fun x => ((g x-P.eval x)*W x)^2) =ᵐ[volume] fun x => ((f x-P.eval x)*W x)^2 := by
    filter_upwards [heq] with x hx
    rw [hx]
  refine ⟨P,hP.congr hh,?_⟩
  unfold energy at *
  rwa [← integral_congr_ae hh]

theorem final_dense (hermite : HermiteInput) : PolyDenseL2 Wfinal :=
  density_transfer hermite Wfinal_smooth.continuous.measurable
    (fun x => (Wfinal_pos x).le) Wfinal_bound

end
end Jackson
