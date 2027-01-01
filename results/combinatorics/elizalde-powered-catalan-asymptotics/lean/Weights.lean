import Product
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace PoweredCatalan
open Filter Topology Finset
open scoped BigOperators
noncomputable section

def fac (n:ℕ) : ℝ := n.factorial
lemma fac_pos (n:ℕ) : 0<fac n := by unfold fac; exact_mod_cast Nat.factorial_pos n
lemma fac0 : fac 0=1 := by norm_num [fac]
lemma fac_succ (n:ℕ) : fac (n+1)=(n+1:ℕ)*fac n := by simp [fac,Nat.factorial_succ]
lemma fac_mono {m n:ℕ} (h:m≤n) : fac m≤fac n := by unfold fac; exact_mod_cast Nat.factorial_le h
lemma invfac_sum : Summable (fun n:ℕ=>1/fac n) := by simpa [fac] using Real.summable_pow_div_factorial 1

/-- Finite product of j/(j+r), r=1,…,l. -/
def R (j l:ℕ) : ℝ := (j:ℝ)^l*fac j/fac (j+l)
lemma R0 (j:ℕ) : R j 0=1 := by simp [R,(fac_pos j).ne']
lemma R_nonneg (j l:ℕ) : 0≤R j l := by unfold R; exact div_nonneg (mul_nonneg (by positivity) (fac_pos _).le) (fac_pos _).le
lemma R_step (j l:ℕ) : R j (l+1)=R j l*((j:ℝ)/((j+l+1:ℕ):ℝ)) := by
  unfold R
  rw [pow_succ,show j+(l+1)=j+l+1 by omega,fac_succ]
  field_simp [(fac_pos (j+l)).ne',show ((j+l+1:ℕ):ℝ)≠0 by positivity]
  <;> ring
lemma fraction_bound (j l:ℕ) : (j:ℝ)/((j+l+1:ℕ):ℝ)≤1 := by
  rw [div_le_one₀ (by positivity)]
  exact_mod_cast (show j≤j+l+1 by omega)
lemma R_le_one (j l:ℕ) : R j l≤1 := by
  induction l with
  | zero=>rw [R0]
  | succ l ih=>
    rw [R_step]
    exact (mul_le_mul_of_nonneg_left (fraction_bound _ _) (R_nonneg _ _)).trans (by simpa using ih)

def Lterm (j l:ℕ) : ℝ := R j l/fac l
def L (j:ℕ) : ℝ := ∑' l:ℕ,(-1:ℝ)^l*Lterm j l
lemma Lterm_nonneg (j l:ℕ) : 0≤Lterm j l := div_nonneg (R_nonneg _ _) (fac_pos _).le
lemma Lterm_bound (j l:ℕ) : Lterm j l≤1/fac l :=
  div_le_div_of_nonneg_right (R_le_one _ _) (fac_pos _).le
lemma Lterm_sum (j:ℕ) : Summable (Lterm j) :=
  invfac_sum.of_nonneg_of_le (Lterm_nonneg j) (Lterm_bound j)
lemma Lterm_antitone (j:ℕ) : Antitone (Lterm j) := by
  apply antitone_nat_of_succ_le
  intro l
  unfold Lterm
  exact ((div_le_div_of_nonneg_right
    (by rw [R_step]; simpa using mul_le_mul_of_nonneg_left (fraction_bound j l) (R_nonneg j l))
    (fac_pos (l+1)).le)).trans
    (div_le_div_of_nonneg_left (R_nonneg j l) (fac_pos l) (fac_mono (Nat.le_succ l)))
lemma L_bounds (j:ℕ) : 0<L j ∧ L j≤1 := by
  have H := (Lterm_sum j).tendsto_alternating_series_tsum
  have hl := (Lterm_antitone j).alternating_series_le_tendsto H 1
  have hu := (Lterm_antitone j).tendsto_le_alternating_series H 0
  have he : Lterm j 0=1 := by rw [Lterm,R0,fac0,div_one]
  have he' : Lterm j 1=(j:ℝ)/((j+1:ℕ):ℝ) := by
    rw [Lterm,show 1=0+1 by rfl,R_step,R0,one_mul]
    norm_num [fac]
  change _ ≤ L j at hl
  change L j ≤ _ at hu
  norm_num [sum_range_succ,he,he'] at hl hu
  refine ⟨?_,hu⟩
  have hp : (j:ℝ)<((j+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self j
  have hdiv := (div_lt_one (show 0<((j+1:ℕ):ℝ) by positivity)).2 hp
  push_cast at hdiv
  linarith

lemma ratio_limit (l:ℕ) : Tendsto (fun j:ℕ=>R j l) atTop (𝓝 1) := by
  induction l with
  | zero=>simp only [R0];exact tendsto_const_nhds
  | succ l ih=>
    have H : Tendsto (fun j:ℕ=>((l+1:ℕ):ℝ)/j) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have H₁ : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have K := H₁.div (H₁.add H) (by norm_num : (1:ℝ)+0≠0)
    have Hf : Tendsto (fun j:ℕ=>(j:ℝ)/((j+l+1:ℕ):ℝ)) atTop (𝓝 1) := by
      apply Tendsto.congr' _ (by simpa using K)
      filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
      have h : (j:ℝ)≠0 := by positivity
      change 1/(1+((l:ℝ)+1)/(j:ℝ))=(j:ℝ)/((j+l+1:ℕ):ℝ)
      push_cast
      field_simp
      <;> ring
    simpa [R_step,one_mul] using ih.mul Hf

lemma Lterm_limit (l:ℕ) : Tendsto (fun j:ℕ=>Lterm j l) atTop (𝓝 (1/fac l)) :=
  (ratio_limit l).div_const _
lemma L_limit : Tendsto L atTop (𝓝 (Real.exp (-1))) := by
  have hex : (∑' l:ℕ,(-1:ℝ)^l*(1/fac l))=Real.exp (-1) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    simp [fac,div_eq_mul_inv]
  have invanti : Antitone (fun l:ℕ=>1/fac l) := by
    intro m n h
    exact div_le_div_of_nonneg_left (by norm_num) (fac_pos _) (fac_mono h)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp invfac_sum.tendsto_atTop_zero (ε/3) (by positivity)
  have hinv : 1/fac N < ε/3 := by
    have H:=hN N le_rfl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by norm_num) (fac_pos N).le)] at H
    exact H
  have Hlim : Tendsto (fun j:ℕ=>∑ l∈range N,(-1:ℝ)^l*Lterm j l) atTop
      (𝓝 (∑ l∈range N,(-1:ℝ)^l*(1/fac l))) := by
    apply tendsto_finset_sum
    intro l _
    exact (Lterm_limit l).const_mul _
  obtain ⟨J,hJ⟩:=Metric.tendsto_atTop.mp Hlim (ε/3) (by positivity)
  refine ⟨J,?_⟩
  intro j hj
  have e1 := alternating_series_error_bound (Lterm j) (Lterm_antitone j) (Lterm_sum j) N
  change |L j - ∑ l∈range N,(-1:ℝ)^l*Lterm j l|≤Lterm j N at e1
  have e2 := hJ j hj
  have e3 := alternating_series_error_bound (fun l:ℕ=>1/fac l) invanti invfac_sum N
  rw [hex,abs_sub_comm] at e3
  rw [Real.dist_eq] at e2 ⊢
  let a:=∑ l∈range N,(-1:ℝ)^l*Lterm j l
  let c:=∑ l∈range N,(-1:ℝ)^l*(1/fac l)
  have e : L j-Real.exp (-1)=(L j-a)+(a-c)+(c-Real.exp (-1)) := by ring
  rw [e]
  have ee : |L j-a+(a-c)+(c-Real.exp (-1))|≤|L j-a|+|a-c|+|c-Real.exp (-1)| :=
    (abs_add_le (L j-a+(a-c)) (c-Real.exp (-1))).trans (add_le_add (abs_add_le (L j-a) (a-c)) le_rfl)
  exact lt_of_le_of_lt ee (by
    change |L j-a|+|a-c|+|c-Real.exp (-1)|<ε
    linarith [Lterm_bound j N])
end
end PoweredCatalan
