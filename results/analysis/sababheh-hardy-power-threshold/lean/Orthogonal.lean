import Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace HardyPower
open Filter Topology MeasureTheory Set Real Finset
open scoped ENNReal BigOperators
noncomputable section

lemma continuous_integrable_circle {f:ℝ→ℂ} (h:Continuous f) : Integrable f μcircle := by
  unfold μcircle
  exact ((h.integrableOn_Icc (a:=0) (b:=2*π)).mono_set Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top

lemma circle_phase (n:ℤ) :
    (∫ x,phase (n:ℝ) x ∂μcircle) = if n=0 then (1:ℂ) else 0 := by
  unfold μcircle
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity)]
  rw [←intervalIntegral.integral_of_le (by positivity : 0≤2*π)]
  by_cases hn:n=0
  · subst n
    simp only [Int.cast_zero,phase_zero,if_pos rfl,intervalIntegral.integral_const,sub_zero,smul_smul]
    field_simp [Real.pi_ne_zero]
    <;> simp
  · have hc : (n:ℂ)*Complex.I≠0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    have H (x:ℝ) : phase (n:ℝ) x=Complex.exp (((n:ℂ)*Complex.I)*(x:ℂ)) := by
      unfold phase; congr 1; push_cast; ring
    simp_rw [H]
    rw [integral_exp_mul_complex hc]
    have E : Complex.exp (((n:ℂ)*Complex.I)*((2*π:ℝ):ℂ))=1 := by
      rw [show (n:ℂ)*Complex.I*((2*π:ℝ):ℂ)=(n:ℂ)*(2*Real.pi*Complex.I) by push_cast;ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [E]
    simp [hn]

lemma phase_prod (i j:ℤ) (x:ℝ) :
    phase (i:ℝ) x*phase (j:ℝ) x=phase ((i+j:ℤ):ℝ) x := by rw [Int.cast_add,phase_add]
lemma phase_fourier (i n:ℤ) :
    FT μcircle (phase (i:ℝ)) (n:ℝ)=if i=n then (1:ℂ) else 0 := by
  unfold FT
  simp_rw [←phase_add]
  rw [←Int.cast_neg,←Int.cast_add,circle_phase]
  simp [add_neg_eq_zero]

/-- Analytic finite Dirichlet polynomial and its normalized square. -/
def dir (N:ℕ) (x:ℝ) : ℂ := ∑ k∈range N,phase (k:ℝ) x
def ck (N:ℕ) (x:ℝ) : ℂ := ((N:ℂ)⁻¹)*(dir N x)^2
lemma dir_cont (N:ℕ) : Continuous (dir N) := by
  unfold dir
  exact continuous_finsetSum _ (fun k _=>phase_cont _)
lemma ck_cont (N:ℕ) : Continuous (ck N) := continuous_const.mul ((dir_cont N).pow 2)
lemma ck_integrable (N:ℕ) : Integrable (ck N) μcircle := continuous_integrable_circle (ck_cont N)

lemma dir_conj (N:ℕ) (x:ℝ) : star (dir N x)=∑ j∈range N,phase (-(j:ℝ)) x := by
  unfold dir
  change (starRingEnd ℂ) (∑ k∈range N,phase (k:ℝ) x)=_
  rw [map_sum]
  apply sum_congr rfl;intro j _;exact phase_neg _ _

lemma dir_pair (N:ℕ) (x:ℝ) :
    ((‖dir N x‖^2:ℝ):ℂ)=∑ i∈range N,∑ j∈range N,phase (((i:ℤ)-(j:ℤ):ℤ):ℝ) x := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  change dir N x*star (dir N x)=_
  rw [dir_conj,dir,sum_mul]
  simp_rw [mul_sum,←phase_add]
  push_cast
  rfl

lemma dir_norm_integral (N:ℕ) : (∫ x, ‖dir N x‖^2 ∂μcircle)=(N:ℝ) := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal (μ:=μcircle) (f:=fun x=>‖dir N x‖^2)]
  simp_rw [dir_pair]
  rw [integral_finsetSum]
  · have H (i:ℕ) : (∫ x,∑ j∈range N,phase (((i:ℤ)-(j:ℤ):ℤ):ℝ) x ∂μcircle)=
                 ∑ j∈range N, if i=j then (1:ℂ) else 0 := by
      rw [integral_finsetSum]
      · apply sum_congr rfl;intro j _
        rw [circle_phase]
        split_ifs <;> first | rfl | (exfalso; omega)
      · intro j _;exact continuous_integrable_circle (phase_cont _)
    simp_rw [H]
    calc
      _ = ∑ i∈range N,(1:ℂ) := by
        apply sum_congr rfl;intro i hi
        rw [sum_eq_single i]
        · simp
        · intro j hj hji; rw [if_neg (Ne.symm hji)]
        · intro hnot; contradiction
      _ = _ := by simp
  · intro i _; exact continuous_integrable_circle (continuous_finsetSum _ (fun j _=>phase_cont _))
lemma ck_norm (N:ℕ) (hN:0<N) : L1norm μcircle (ck N)=1 := by
  unfold L1norm
  simp_rw [ck,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  rw [integral_const_mul,dir_norm_integral,inv_mul_cancel₀ (by exact_mod_cast hN.ne')]

/-- Fourier coefficients of the polynomial are nonnegative triangular counts,
with negative frequencies exactly zero. -/
def cnt (N:ℕ) (n:ℤ) : ℝ := ∑ i∈range N,∑ j∈range N,if (i:ℤ)+(j:ℤ)=n then (1:ℝ) else 0
lemma cnt_nonneg (N:ℕ) (n:ℤ) : 0≤cnt N n := by
  unfold cnt
  apply sum_nonneg;intro i _
  apply sum_nonneg;intro j _
  split_ifs <;> norm_num

lemma pair_expand (N:ℕ) (x:ℝ) :
    (dir N x)^2=∑ i∈range N,∑ j∈range N,phase (((i:ℤ)+(j:ℤ):ℤ):ℝ) x := by
  unfold dir
  rw [pow_two,sum_mul]
  simp_rw [mul_sum,←phase_add]
  push_cast
  rfl

lemma ck_fourier (N:ℕ) (n:ℤ) : FT μcircle (ck N) n = ((cnt N n/(N:ℝ):ℝ):ℂ) := by
  unfold ck
  rw [FT_smul]
  unfold FT
  simp_rw [pair_expand,sum_mul]
  rw [integral_finsetSum]
  · have H (i:ℕ) : (∫ x, ∑ j∈range N, phase (((i:ℤ)+(j:ℤ):ℤ):ℝ) x*phase (-(n:ℝ)) x ∂μcircle) =
               ∑ j∈range N, if (i:ℤ)+(j:ℤ)=n then (1:ℂ) else 0 := by
      rw [integral_finsetSum]
      · apply sum_congr rfl;intro j _
        exact phase_fourier ((i:ℤ)+(j:ℤ)) n
      · intro j _; exact continuous_integrable_circle ((phase_cont _).mul (phase_cont _))
    simp_rw [H]
    unfold cnt
    push_cast
    rw [div_eq_mul_inv,mul_comm _ (↑N:ℂ)⁻¹]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split_ifs <;> norm_num
  · intro i _; exact continuous_integrable_circle (continuous_finsetSum _ (fun j _=>(phase_cont _).mul (phase_cont _)))

lemma cnt_negative (N:ℕ) {n:ℤ} (hn:n<0) : cnt N n=0 := by
  unfold cnt
  apply sum_eq_zero;intro i _
  apply sum_eq_zero;intro j _
  rw [if_neg];omega

lemma cnt_low (N n:ℕ) (hn:n<N) : cnt N (n:ℤ)=(n+1:ℕ) := by
  unfold cnt
  have H (i:ℕ) : (∑ j∈range N, if (i:ℤ)+(j:ℤ)=(n:ℤ) then (1:ℝ) else 0)= if i≤n then 1 else 0 := by
    by_cases h:i≤n
    · rw [if_pos h]
      rw [sum_eq_single (n-i)]
      · rw [if_pos (by omega)]
      · intro j hj hji; rw [if_neg];omega
      · intro hnot;exfalso;apply hnot;exact mem_range.mpr (by omega)
    · rw [if_neg h]
      apply sum_eq_zero;intro j _
      rw [if_neg];omega
  simp_rw [H]
  rw [←sum_filter]
  have E : (range N).filter (fun i=>i≤n)=range (n+1) := by
    ext i
    simp only [mem_filter,Finset.mem_range]
    omega
  rw [E]
  simp
end
end HardyPower
