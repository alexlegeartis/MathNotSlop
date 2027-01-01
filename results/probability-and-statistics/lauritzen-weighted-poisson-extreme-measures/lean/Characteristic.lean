import Moments
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Lauritzen

def phaseExp (q:ℝ) (h n:ℕ) (u:ℝ) : ℂ := ∑ i∈Ico h n,
  ((q^(i+1):ℝ):ℂ)*(Complex.exp (Complex.I*((i+1:ℕ):ℂ)*(u:ℂ))-1-Complex.I*((i+1:ℕ):ℂ)*(u:ℂ))
def psi (q:ℝ) (h n:ℕ) (u:ℝ) : ℂ := Complex.exp (phaseExp q h n u)
def gaussChar (v:ℝ) : ℂ := (Real.exp (-v^2/2):ℝ)

lemma psi_norm (q:ℝ) (h n:ℕ) (u:ℝ) : ‖psi q h n u‖=Real.exp (-phaseLoss q h n u) := by
  rw [psi,Complex.norm_exp]
  congr 1
  unfold phaseExp phaseLoss
  rw [←sum_neg_distrib,Complex.re_sum]
  apply sum_congr rfl; intro i hi
  have he : Complex.I*((i+1:ℕ):ℂ)*(u:ℂ)=(((((i+1:ℕ):ℝ)*u):ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he]
  simp only [Complex.mul_re,Complex.exp_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.one_re,Complex.I_re,Complex.I_im]
  norm_num; ring
lemma psi_continuous (q:ℝ) (h n:ℕ) : Continuous (psi q h n) := by unfold psi phaseExp; fun_prop

-- A global third-order bound (not only a small-argument Taylor bound).
lemma imaginary_taylor (z:ℝ) :
    ‖Complex.exp ((z:ℂ)*Complex.I)-1-(z:ℂ)*Complex.I+(z:ℂ)^2/2‖ ≤ (Real.exp 1+4)*|z|^3 := by
  let w:ℂ:=(z:ℂ)*Complex.I
  have hwn : ‖w‖=|z| := by simp [w,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases hz:|z|≤1
  · have H:=Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
    have Hsum : (∑ i∈range 3,w^i/(i.factorial:ℂ))=1+w-(z:ℂ)^2/2 := by
      norm_num [Finset.sum_range_succ,w,pow_two,Complex.I_mul_I]; ring_nf; simp [Complex.I_sq]; ring
    rw [Hsum,hwn] at H
    have he : Complex.exp w - (1+w-(z:ℂ)^2/2)=Complex.exp w-1-w+(z:ℂ)^2/2 := by ring
    rw [he] at H
    change ‖Complex.exp w-1-w+(z:ℂ)^2/2‖ ≤ _
    exact H.trans (mul_le_mul_of_nonneg_left (show Real.exp |z|≤Real.exp 1+4 from (Real.exp_le_exp.mpr hz).trans (by linarith)) (by positivity)) |>.trans_eq (by ring)
  · have hz' : 1≤|z| := le_of_lt (lt_of_not_ge hz)
    have he : ‖Complex.exp w‖=1 := by rw [Complex.norm_exp]; simp [w,Complex.mul_re]
    have H1 := norm_sub_le (Complex.exp w) 1
    have H2 := norm_sub_le (Complex.exp w-1) w
    have H3 := norm_add_le (Complex.exp w-1-w) ((z:ℂ)^2/2)
    rw [he,norm_one] at H1
    rw [hwn] at H2
    rw [norm_div,Complex.norm_pow,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖=2 by norm_num] at H3
    change ‖Complex.exp w-1-w+(z:ℂ)^2/2‖≤_
    have H : 1≤|z|^3 := one_le_pow₀ hz'
    have H' : |z|≤|z|^3 := by nlinarith [mul_le_mul_of_nonneg_left hz' (abs_nonneg z),mul_le_mul_of_nonneg_left hz' (sq_nonneg |z|)]
    have H'' : |z|^2≤|z|^3 := by nlinarith [mul_le_mul_of_nonneg_left hz' (sq_nonneg |z|)]
    nlinarith [Real.exp_pos 1,mul_nonneg (Real.exp_pos 1).le (show 0≤|z|^3 by positivity)]

lemma exponent_error {q:ℝ} (hq:0≤q) (h n:ℕ) (u:ℝ) :
    ‖phaseExp q h n u-((-(moment 2 q h n)*u^2/2:ℝ):ℂ)‖≤(Real.exp 1+4)*|u|^3*moment 3 q h n := by
  let a := fun i:ℕ=>(((i+1:ℕ):ℝ)*u)
  have he : phaseExp q h n u-((-(moment 2 q h n)*u^2/2:ℝ):ℂ)=∑ i∈Ico h n,
      ((q^(i+1):ℝ):ℂ)*(Complex.exp ((a i:ℂ)*Complex.I)-1-(a i:ℂ)*Complex.I+(a i:ℂ)^2/2) := by
    unfold phaseExp moment a
    push_cast
    rw [neg_mul,neg_div,sub_neg_eq_add,Finset.sum_mul,Finset.sum_div,←Finset.sum_add_distrib]
    apply sum_congr rfl; intro i hi
    have E : Complex.I*((i:ℂ)+1)*(u:ℂ)=((i:ℂ)+1)*(u:ℂ)*Complex.I:=by ring
    rw [E]; ring
  rw [he]
  calc
    _≤∑ i∈Ico h n, ‖((q^(i+1):ℝ):ℂ)*(Complex.exp ((a i:ℂ)*Complex.I)-1-(a i:ℂ)*Complex.I+(a i:ℂ)^2/2)‖ := norm_sum_le _ _
    _≤∑ i∈Ico h n,q^(i+1)*((Real.exp 1+4)*|a i|^3) := by
      apply sum_le_sum; intro i hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq _)]
      exact mul_le_mul_of_nonneg_left (imaginary_taylor (a i)) (pow_nonneg hq _)
    _=(Real.exp 1+4)*|u|^3*moment 3 q h n := by
      unfold moment a
      rw [mul_sum]
      apply sum_congr rfl; intro i hi
      rw [abs_mul,abs_of_nonneg (show 0≤(((i+1:ℕ):ℝ)) by positivity),mul_pow]
      ring

lemma scaled_exponent_limit {q:ℕ→ℝ} {n:ℕ→ℕ} (h:ℕ) (v:ℝ)
    (hq:∀ᶠ i in atTop,0<q i) (hn:∀ᶠ i in atTop,h<n i)
    (hthird:Tendsto (fun i=>moment 3 (q i) h (n i)/(sigma (q i) h (n i))^3) atTop (𝓝 0)) :
    Tendsto (fun i=>phaseExp (q i) h (n i) (v/sigma (q i) h (n i))) atTop (𝓝 (((-v^2/2:ℝ)):ℂ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H := hthird.const_mul ((Real.exp 1+4)*|v|^3)
  rw [mul_zero] at H
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ H
  filter_upwards [hq,hn] with i hqi hni
  have hs:=sigma_pos hqi hni
  have he : -(moment 2 (q i) h (n i))*(v/sigma (q i) h (n i))^2/2 = -v^2/2 := by
    rw [←sigma_sq hqi.le]; field_simp [hs.ne']
  have hb:=exponent_error hqi.le h (n i) (v/sigma (q i) h (n i))
  rw [he,abs_div,abs_of_pos hs,div_pow] at hb
  exact hb.trans_eq (by ring)
lemma scaled_psi_limit {q:ℕ→ℝ} {n:ℕ→ℕ} (h:ℕ) (v:ℝ)
    (hq:∀ᶠ i in atTop,0<q i) (hn:∀ᶠ i in atTop,h<n i)
    (hthird:Tendsto (fun i=>moment 3 (q i) h (n i)/(sigma (q i) h (n i))^3) atTop (𝓝 0)) :
    Tendsto (fun i=>psi (q i) h (n i) (v/sigma (q i) h (n i))) atTop (𝓝 (gaussChar v)) := by
  have H := Complex.continuous_exp.continuousAt.tendsto.comp (scaled_exponent_limit h v hq hn hthird)
  change Tendsto (fun i=>Complex.exp (phaseExp (q i) h (n i) (v/sigma (q i) h (n i)))) atTop (𝓝 ((Real.exp (-v^2/2):ℝ):ℂ))
  rw [Complex.ofReal_exp]
  exact H
end Lauritzen
