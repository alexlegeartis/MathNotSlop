import Fiber
import Moments

noncomputable section
open Filter
open scoped BigOperators Topology
namespace Lauritzen

-- Unconditional integer total probability under independent Poisson means q^j.
-- Explicit convolution coefficient from the actual finite integer fiber.
def totalPMF (q:ℝ) (h n:ℕ) (t:ℤ) : ℝ :=
  if t<0 then 0 else Real.exp (-moment 0 q h n)*q^t.toNat*coeff h (n-h) t.toNat

def productAtom (q:ℝ) (x:List ℕ) : ℝ :=
  Real.exp (-moment 0 q 0 x.length)*q^(stat 0 x)*weight x

lemma totalPMF_nat (q:ℝ) (h n t:ℕ) : totalPMF q h n (t:ℤ)=
    Real.exp (-moment 0 q h n)*q^t*coeff h (n-h) t := by simp [totalPMF]
lemma totalPMF_pos {q:ℝ} (hq:0<q) {n:ℕ} (hn:0<n) (t:ℕ) : 0<totalPMF q 0 n (t:ℤ) := by
  rw [totalPMF_nat,Nat.sub_zero]
  exact mul_pos (mul_pos (Real.exp_pos _) (pow_pos hq _)) (coeff_full_pos hn t)
lemma productAtom_nonneg {q:ℝ} (hq:0≤q) (x:List ℕ) : 0≤productAtom q x := by
  unfold productAtom; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq _)) (weight_pos x).le

-- Characteristic Fourier formula below pertains to this exact PMF; it is not
-- an abstract unrelated law or imposed approximation.
lemma tilt_identity {q:ℝ} (hq:0<q) {n t:ℕ} (hn:0<n) {x:List ℕ} (hk:x.length≤n) :
    kernel n t x = productAtom q x * (totalPMF q x.length n ((t:ℤ)-(stat 0 x:ℤ))/totalPMF q 0 n t) := by
  by_cases hs:stat 0 x≤t
  · have he : (t:ℤ)-(stat 0 x:ℤ) = ((t-stat 0 x:ℕ):ℤ) := by omega
    rw [kernel_factor hk hs,he,totalPMF_nat,totalPMF_nat,productAtom,Nat.sub_zero]
    have hsum:=moment_split 0 q hk
    have hE : Real.exp (-moment 0 q 0 x.length)*Real.exp (-moment 0 q x.length n)=Real.exp (-moment 0 q 0 n) := by rw [←Real.exp_add]; congr 1; linarith
    have hm : q^(stat 0 x)*q^(t-stat 0 x)=q^t:=by rw [←pow_add,Nat.add_sub_of_le hs]
    field_simp [(coeff_full_pos hn t).ne',hq.ne',(Real.exp_pos _).ne']
    rw [←hE,←hm]
    ring
  · rw [kernel_stat_zero (by omega : t<stat 0 x)]
    have he : (t:ℤ)-(stat 0 x:ℤ)<0 := by omega
    simp [totalPMF,he]

lemma productAtom_continuous (x:List ℕ) : Continuous (fun q=>productAtom q x) := by
  unfold productAtom moment
  fun_prop
lemma productAtom_single (q:ℝ) (a:ℕ) : productAtom q [a]= Real.exp (-q)*q^a/(a.factorial:ℝ) := by
  unfold productAtom moment stat weight
  norm_num [Nat.Ico_zero_eq_range,Finset.sum_range_succ,div_eq_mul_inv,mul_assoc,stat,weight]
lemma productAtom_single_vanish {q:ℕ→ℝ} (hq:Tendsto q atTop atTop) (a:ℕ) :
    Tendsto (fun n=>productAtom (q n) [a]) atTop (𝓝 0) := by
  simp_rw [productAtom_single,mul_comm (Real.exp _)]
  have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).comp hq
  simpa using H.div_const (a.factorial:ℝ)

end Lauritzen
