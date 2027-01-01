import Stage
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.Eval.Degree
open scoped BigOperators Polynomial Topology
open Filter Set MeasureTheory Polynomial
namespace Jackson
noncomputable section

def energy (W f : ℝ → ℝ) : ℝ := ∫ x, (f x*W x)^2
def nrm (W f : ℝ → ℝ) : ℝ := Real.sqrt (energy W f)
def inside (R : ℝ) : Set ℝ := {x | |x|<R}
def tailEnergy (W f : ℝ → ℝ) (R : ℝ) : ℝ := ∫ x in (inside R)ᶜ, (f x*W x)^2
def tailNorm (W f : ℝ → ℝ) (R : ℝ) : ℝ := Real.sqrt (tailEnergy W f R)
def bmass (r : ℝ) : ℝ := ∫ x in inside r, G x^2
def totalMass : ℝ := ∫ x, G x^2
def approxError (W f : ℝ → ℝ) (d : ℕ) : ℝ :=
  sInf {z : ℝ | ∃ P : ℝ[X], P.natDegree≤d ∧ z=nrm W (fun x => f x-P.eval x)}

theorem inside_eq (r : ℝ) : inside r=Ioo (-r) r := by
  ext x
  change |x|<r ↔ -r<x ∧ x<r
  exact abs_lt
theorem inside_meas (r : ℝ) : MeasurableSet (inside r) := by rw [inside_eq]; exact measurableSet_Ioo
theorem inside_mono {r R : ℝ} (h : r≤R) : inside r⊆inside R :=
  fun _ ht => lt_of_lt_of_le ht h

theorem G_sq (x : ℝ) : G x^2=Real.exp (-2*x^2) := by
  unfold G
  rw [pow_two,← Real.exp_add]
  congr 1; ring

theorem gaussian_pow_integrable (k : ℕ) : Integrable (fun x : ℝ => x^k*G x^2) := by
  have hh := integrable_rpow_mul_exp_neg_mul_sq (show (0:ℝ)<2 by norm_num)
    (show (-1:ℝ)<k by have := Nat.cast_nonneg (α:=ℝ) k; linarith)
  simpa only [Real.rpow_natCast,G_sq] using hh
theorem G_integrable : Integrable (fun x => G x^2) := by
  simpa using gaussian_pow_integrable 0
theorem totalMass_pos : 0<totalMass := by
  exact integral_pos_of_integrable_nonneg_nonzero (G_smooth.continuous.pow 2) G_integrable
    (fun x => sq_nonneg _) (pow_ne_zero _ (G_pos 0).ne')
theorem bmass_pos {r : ℝ} (hr : 0<r) : 0<bmass r := by
  unfold bmass
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) G_integrable.integrableOn]
  have hs : Function.support (fun x => G x^2)=Set.univ := by
    ext x; simp [Function.mem_support,(G_pos x).ne']
  rw [hs,Set.univ_inter,inside_eq,Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith)

theorem compact_energy_integrable {W f : ℝ → ℝ} (hW : Continuous W)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => (f x*W x)^2) := by
  apply ((hf.mul hW).pow 2).integrable_of_hasCompactSupport
  simp only [pow_two]
  exact ((hs.mul_right (f':=W)).mul_right (f':=f*W))

theorem polynomial_gaussian_integrable (P : ℝ[X]) :
    Integrable (fun x : ℝ => P.eval x*G x^2) := by
  simp_rw [Polynomial.eval_eq_sum_range,Finset.sum_mul]
  apply integrable_finsetSum
  intro i _
  have hh := (gaussian_pow_integrable i).const_mul (P.coeff i)
  simpa only [mul_assoc] using hh

theorem poly_sq_integrable {W : ℝ → ℝ} (hW : Continuous W) (hp : ∀ x, 0≤W x)
    (hG : ∀ x, W x≤G x) (P : ℝ[X]) : Integrable (fun x => (P.eval x*W x)^2) := by
  have hh := polynomial_gaussian_integrable (P^2)
  apply hh.mono' (((P.continuous.mul hW).pow 2).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Polynomial.eval_pow]
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp x) (hG x) 2) (sq_nonneg _)

theorem cross_integrable {W f : ℝ → ℝ} (hW : Continuous W) (hf : Continuous f)
    (hs : HasCompactSupport f) (P : ℝ[X]) :
    Integrable (fun x => P.eval x*f x*W x^2) :=
  ((P.continuous.mul hf).mul (hW.pow 2)).integrable_of_hasCompactSupport (hs.mul_left.mul_right)

theorem even_monomial_zero (j k : ℕ) (hk : k≤j) :
    ∫ x : ℝ, x^(2*k)*Fj j x*Wfinal x^2=0 := by
  have h := frozen_moment j (⟨k,by omega⟩ : Fin (j+1))
  simpa [moment,pow_mul] using h

theorem odd_monomial_zero (j k : ℕ) :
    ∫ x : ℝ, x^(2*k+1)*Fj j x*Wfinal x^2=0 := by
  let f : ℝ → ℝ := fun x => x^(2*k+1)*Fj j x*Wfinal x^2
  have hf (x : ℝ) : f (-x) = -f x := by
    dsimp [f]
    rw [Fj_even,Wfinal_even,pow_succ (-x) (2*k),pow_succ x (2*k),pow_mul (-x) 2 k,pow_mul x 2 k,neg_sq]
    ring
  have hh := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding f
  change (∫ x, f (-x))=∫ x, f x at hh
  simp_rw [hf,integral_neg] at hh
  change ∫ x, f x=0
  linarith

theorem monomial_zero (j k : ℕ) (hk : k≤j) :
    ∫ x : ℝ, x^k*Fj j x*Wfinal x^2=0 := by
  have h : k=2*(k/2) ∨ k=2*(k/2)+1 := by omega
  rcases h with h | h
  · rw [h]
    exact even_monomial_zero j (k/2) (by omega)
  · rw [h]
    exact odd_monomial_zero j (k/2)

theorem polynomial_zero (j : ℕ) (P : ℝ[X]) (hP : P.natDegree≤j) :
    ∫ x : ℝ, P.eval x*Fj j x*Wfinal x^2=0 := by
  simp_rw [Polynomial.eval_eq_sum_range,Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => by
    have hh := cross_integrable Wfinal_smooth.continuous (Fj_smooth j).continuous (Fj_compact j) (monomial k (P.coeff k))
    simpa [Polynomial.eval_monomial,mul_assoc] using hh)]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k≤j := by have := Finset.mem_range.mp hk; omega
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have hz : (∫ x : ℝ, x^k * (Fj j x * Wfinal x^2))=0 := by
    simpa only [mul_assoc] using monomial_zero j k hk'
  rw [hz,mul_zero]

theorem energy_nonneg (W f : ℝ → ℝ) : 0≤energy W f := integral_nonneg (fun _ => sq_nonneg _)
theorem nrm_nonneg (W f : ℝ → ℝ) : 0≤nrm W f := Real.sqrt_nonneg _
theorem nrm_sq (W f : ℝ → ℝ) : (nrm W f)^2=energy W f := Real.sq_sqrt (energy_nonneg _ _)
theorem tail_nonneg (W f : ℝ → ℝ) (R : ℝ) : 0≤tailEnergy W f R := integral_nonneg (fun _ => sq_nonneg _)
theorem tailNorm_sq (W f : ℝ → ℝ) (R : ℝ) : (tailNorm W f R)^2=tailEnergy W f R :=
  Real.sq_sqrt (tail_nonneg _ _ _)

theorem orthog_energy (j : ℕ) (P : ℝ[X]) (hP : P.natDegree≤j) :
    energy Wfinal (fun x => Fj j x-P.eval x) = energy Wfinal (Fj j)+energy Wfinal P.eval := by
  have hU := Wfinal_smooth.continuous
  have hf := (Fj_smooth j).continuous
  have h1 := compact_energy_integrable hU hf (Fj_compact j)
  have h2 := poly_sq_integrable hU (fun x => (Wfinal_pos x).le) Wfinal_bound P
  have h3 := cross_integrable hU hf (Fj_compact j) P
  unfold energy
  have heq : (fun x : ℝ => ((Fj j x - P.eval x) * Wfinal x)^2) =
      fun x => (Fj j x*Wfinal x)^2+(P.eval x*Wfinal x)^2-
        2*(P.eval x*Fj j x*Wfinal x^2) := by
    funext x; ring
  rw [heq]
  have h12 : Integrable (fun x => (Fj j x*Wfinal x)^2+(P.eval x*Wfinal x)^2) := h1.add h2
  rw [integral_sub h12 (h3.const_mul 2),integral_add h1 h2,
    integral_const_mul,polynomial_zero j P hP,mul_zero,sub_zero]

theorem approx_eq (d j : ℕ) (h : d≤j) : approxError Wfinal (Fj j) d=nrm Wfinal (Fj j) := by
  let S := {z : ℝ | ∃ P : ℝ[X], P.natDegree≤d ∧ z=nrm Wfinal (fun x => Fj j x-P.eval x)}
  have hm : nrm Wfinal (Fj j)∈S := by
    refine ⟨0,by simp,?_⟩
    congr 1
    funext x; simp
  have hlo : ∀ z∈S, nrm Wfinal (Fj j)≤z := by
    rintro z ⟨P,hP,rfl⟩
    unfold nrm
    apply Real.sqrt_le_sqrt
    rw [orthog_energy _ _ (hP.trans h)]
    linarith [energy_nonneg Wfinal P.eval]
  change sInf S=_
  exact le_antisymm (csInf_le ⟨_,hlo⟩ hm) (le_csInf ⟨_,hm⟩ hlo)

theorem energy_bound_of_pointwise {W f : ℝ → ℝ} (L : ℝ) (hL : 0≤L)
    (hf : Integrable (fun x => (f x*W x)^2))
    (hpt : ∀ x, |f x*W x|≤L*G x) :
    nrm W f≤L*Real.sqrt totalMass := by
  have hq := G_integrable.const_mul (L^2)
  have hh : energy W f≤L^2*totalMass := by
    unfold energy totalMass
    rw [← integral_const_mul]
    apply integral_mono hf hq
    intro x
    have h := pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
    simpa [sq_abs,mul_pow] using h
  have hm : 0≤L*Real.sqrt totalMass := mul_nonneg hL (Real.sqrt_nonneg _)
  have hms : (L*Real.sqrt totalMass)^2=L^2*totalMass := by
    rw [mul_pow,Real.sq_sqrt totalMass_pos.le]
  have hn := nrm_nonneg W f
  nlinarith [nrm_sq W f, sq_nonneg (nrm W f-L*Real.sqrt totalMass)]

theorem stage_energy_upper (j : ℕ) :
    nrm Wfinal (Fj j)≤(SP j).K*Real.sqrt totalMass := by
  apply energy_bound_of_pointwise (SP j).K (SP j).Kpos.le
    (compact_energy_integrable Wfinal_smooth.continuous (Fj_smooth j).continuous (Fj_compact j))
  intro x
  rw [abs_mul,abs_of_pos (Wfinal_pos x)]
  exact (mul_le_mul_of_nonneg_right (final_witness_bound j x) (Wfinal_pos x).le).trans
    (mul_le_mul_of_nonneg_left (Wfinal_bound x) (SP j).Kpos.le)

theorem derivative_energy_upper (j : ℕ) :
    nrm Wfinal (deriv (Fj j))≤
      ((SP j).a^2/(((j:ℝ)+1)*(SP j).K))*Real.sqrt totalMass := by
  have hK := (SP j).Kpos
  apply energy_bound_of_pointwise _ (by positivity)
    (compact_energy_integrable Wfinal_smooth.continuous
      ((Fj_smooth j).continuous_deriv (by norm_num)) (Fj_compact j).deriv)
    (final_derivative_bound j)

theorem central_energy_lower (j : ℕ) {R r : ℝ} (hr : 0<r) (hr₁ : r≤1) (hrR : r≤R) :
    (SP j).a^2*bmass r≤energy Wfinal (Fj j)-tailEnergy Wfinal (Fj j) R := by
  have h1 := compact_energy_integrable Wfinal_smooth.continuous (Fj_smooth j).continuous (Fj_compact j)
  have hs := integral_add_compl (inside_meas R) h1
  unfold energy tailEnergy
  have hmono : (∫ x in inside r, (Fj j x*Wfinal x)^2)≤∫ x in inside R, (Fj j x*Wfinal x)^2 :=
    setIntegral_mono_set h1.integrableOn (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall (inside_mono hrR))
  have hcenter : (∫ x in inside r, (Fj j x*Wfinal x)^2) =
      (aa (Ws j).w j (SP j).e)^2*bmass r := by
    unfold bmass
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (inside_meas r)
    intro x hx
    have hx' : x^2≤1 := by
      have hh : |x|<r := hx
      have ht : |x|≤1 := hh.le.trans hr₁
      nlinarith [abs_nonneg x,sq_abs x]
    change (Fj j x*Wfinal x)^2=(aa (Ws j).w j (SP j).e)^2*G x^2
    rw [Fj_small j hx',Wfinal_center x hx',mul_pow]
  rw [hcenter] at hmono
  have hpow : (SP j).a^2≤(aa (Ws j).w j (SP j).e)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (SP j).apos.le (SP j).acentral 2
  have hh := (mul_le_mul_of_nonneg_right hpow (bmass_pos hr).le).trans hmono
  linarith

end
end Jackson
