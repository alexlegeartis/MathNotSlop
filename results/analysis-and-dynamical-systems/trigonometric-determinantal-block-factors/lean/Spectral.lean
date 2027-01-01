module
public import KernelBasics
public import Growth

@[expose] public section
open scoped ENNReal NNReal Topology
open MeasureTheory Filter Polynomial Finset
namespace TDBF

/-- A pole at the reciprocal, approached radially from inside its disk. -/
def RadialPole (a : ℕ→ℂ) (z : ℂ) : Prop :=
  ∀ ε M : ℝ, 0<ε → 0<M → ∃ u : ℝ, 0<u ∧ u<1 ∧ 1-ε<u ∧
    M < ‖∑' n : ℕ,a n*((u:ℂ)/z)^n‖

/-- Standard partial fractions for a finite polynomial-exponential sequence
(Stanley, Enumerative Combinatorics I, Thm 4.1.1). -/
def PartialFractionPole : Prop :=
  ∀ (S : Finset ℤ) (P : ℤ→ℂ[X]) (β : ℤ→ℂ) (r : ℝ),
    0<r → Function.Injective β → (∀ i∈S, ‖β i‖=r) →
    ∀ j∈S, P j≠0 →
    RadialPole (fun n=>∑ i∈S,(P i).eval (n:ℂ)*β i^n) (β j)

/-- Standard scalar resolvent power-series formula and local boundedness on
the resolvent set, for bounded operators on a complex Banach space. -/
def BoundaryResolvent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] : Prop :=
  ∀ (T : E→L[ℂ] E) (v : E) (L : E→L[ℂ] ℂ) (z : ℂ) (r : ℝ),
    0<r → ‖z‖=r → (∀ w∈spectrum ℂ T,‖w‖≤r) →
    RadialPole (fun n=>L ((T^n) v)) z → z∈spectrum ℂ T

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Compact positive operators on complex L²: finite cyclic peripheral
spectrum (classical Lotz/Krieger; Glück 2016, §2). -/
def CompactPeripheralRoots : Prop :=
  ∀ (T : L2 μ→L[ℂ] L2 μ), IsCompactOperator T →
    (∀ f, PositiveL μ f → PositiveL μ (T f)) →
    ∀ (z : ℂ) (r : ℝ), 0<r → ‖z‖=r → z∈spectrum ℂ T →
    (∀ w∈spectrum ℂ T,‖w‖≤r) → ∃ n : ℕ, 0<n ∧ (z/(r:ℂ))^n=1

noncomputable def intLinear : L2 μ →ₗ[ℂ] ℂ where
  toFun := fun f=>∫ x, f x ∂μ
  map_add' f g := by
    calc
      _ = ∫ x, f x+g x ∂μ := integral_congr_ae (Lp.coeFn_add f g)
      _ = _ := integral_add (lp_integrable μ f) (lp_integrable μ g)
  map_smul' c f := by
    calc
      _ = ∫ x,c • f x ∂μ := integral_congr_ae (Lp.coeFn_smul c f)
      _ = _ := integral_smul c (fun x=>f x)

noncomputable def intCLM : L2 μ→L[ℂ] ℂ :=
  (intLinear μ).mkContinuous 1 fun f=>by
    simp only [intLinear,LinearMap.coe_mk,AddHom.coe_mk,one_mul]
    exact (norm_integral_le_integral_norm _).trans (lp_norm_int μ f)

theorem oneL_ne_zero : oneL μ ≠ 0 := by
  intro h
  have he := oneL_ae μ
  rw [h] at he
  have hh : (fun _ : Ω=>(0:ℂ)) =ᵐ[μ] (fun _=>1) := (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=μ)).symm.trans he
  simp at hh

theorem base_ofReal_norm (k t : ℕ) : ((‖base k t‖:ℝ):ℂ)=base k t := by
  unfold base
  simp [norm_pow,norm_inv]

theorem α_div_norm (k t : ℕ) (e : ℤ) :
    α k t e / (‖base k t‖:ℂ) = (w^t)^e := by
  rw [base_ofReal_norm,α,mul_comm,mul_div_assoc,div_self (base_ne k t),mul_one]

/-- The nonperiodic determinant frequencies preclude a positive bounded
compact kernel. All three literature inputs above are generic theorems. -/
theorem no_kernel_moment (hPF : PartialFractionPole)
    (hR : BoundaryResolvent (L2 μ)) (hP : CompactPeripheralRoots μ)
    (k t : ℕ) (ht : 0<t) (hdiv : k=0 ∨ k∣t)
    (K : KernelOp μ) (hm : ∀ n : ℕ, K.moment n=run k (t*n)) : False := by
  letI : Nontrivial (L2 μ) := nontrivial_of_ne (oneL μ) 0 (oneL_ne_zero μ)
  let r := ‖base k t‖
  have hr : 0<r := norm_pos_iff.mpr (base_ne k t)
  obtain ⟨C,hC,D,hbound⟩ := run_bound k t hdiv
  have hs : ∀ z∈spectrum ℂ K.T,‖z‖≤r := by
    intro z hz
    apply spectrum_le_of_shifted_bound K.T r C hr hC D _ hz
    intro n
    exact (K.power_shift_bound n).trans (by rw [hm]; exact hbound n)
  have he := hPF (freqSet k) (runPoly k t) (α k t) r hr (α_inj k t ht)
    (fun e _=>α_norm k t e) 2 (freq_two_mem k) (runPoly_two_ne k t ht)
  have hsEq : (fun n : ℕ=>intCLM μ ((K.T^n) (oneL μ))) =
      fun n : ℕ=>∑ e∈freqSet k,(runPoly k t e).eval (n:ℂ)*α k t e^n := by
    funext n
    change K.moment n=_
    rw [hm,run_exponential_polynomial k t n hdiv]
  rw [←hsEq] at he
  have hspec := hR K.T (oneL μ) (intCLM μ) (α k t 2) r hr (α_norm k t 2) hs he
  obtain ⟨n,hn,hh⟩ := hP K.T K.compactT (fun _ hf=>K.positive hf)
    (α k t 2) r hr (α_norm k t 2) hspec hs
  change (α k t 2 / (‖base k t‖:ℂ))^n=1 at hh
  rw [α_div_norm] at hh
  exact α_two_nonperiodic t n ht hn hh

#print axioms TDBF.no_kernel_moment
end TDBF
