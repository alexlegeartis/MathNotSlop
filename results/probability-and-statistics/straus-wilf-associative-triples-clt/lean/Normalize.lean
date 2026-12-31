import Cumulant

noncomputable section
open Finset
open scoped BigOperators
namespace StrausWilf

/-- Precisely Brockwell (1967), p.846 equation (3.10), the already
published variance of the actual uniformly random table count, not the
unresolved higher-cumulant theorem. -/
def BrockwellVarianceLaw : Prop := ∀ n:ℕ,0<n →
    variance (@X n)=(n:ℝ)^2+25*n-37-189*(n:ℝ)⁻¹+
      502*((n:ℝ)⁻¹)^2-178*((n:ℝ)⁻¹)^3-476*((n:ℝ)⁻¹)^4+352*((n:ℝ)⁻¹)^5

lemma variance_bound (br:BrockwellVarianceLaw){n:ℕ}(hn:100≤n) :
    ((n:ℝ)/2)^2≤variance (@X n) := by
  have hnR : (100:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<n := by omega
  have hi : 0≤(n:ℝ)⁻¹ := by positivity
  have hi1 : (n:ℝ)⁻¹≤1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
  have h2 : (0:ℝ)≤((n:ℝ)⁻¹)^2 := by positivity
  have h3 : ((n:ℝ)⁻¹)^3≤1 := pow_le_one₀ hi hi1
  have h4 : ((n:ℝ)⁻¹)^4≤1 := pow_le_one₀ hi hi1
  have h5 : 0≤((n:ℝ)⁻¹)^5 := by positivity
  rw [br n hn0]
  nlinarith only [hnR,hi1,h2,h3,h4,h5,sq_nonneg ((n:ℝ)-100)]

lemma sigma_bound (br:BrockwellVarianceLaw){n:ℕ}(hn:100≤n):
    (n:ℝ)/2≤Real.sqrt (variance (@X n)) := by
  have h:=variance_bound br hn
  have hp:0≤variance (@X n):=(sq_nonneg _).trans h
  have he:((n:ℝ)/2)^2≤(Real.sqrt (variance (@X n)))^2:=by rwa [Real.sq_sqrt hp]
  exact (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) (by norm_num:2≠0)).mp he

lemma expect_affine {Ω:Type*} [Fintype Ω] [Nonempty Ω] (Y:Ω→ℝ) (a b:ℝ) :
    expect (fun w=>a*Y w+b)=a*expect Y+b := by
  unfold expect
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have hc : (Fintype.card Ω:ℝ)≠0 := by positivity
  field_simp

lemma standard_affine {Ω:Type*} [Fintype Ω](Y:Ω→ℝ):
    standardized Y=(fun w=>(Real.sqrt (variance Y))⁻¹*Y w-
      (Real.sqrt (variance Y))⁻¹*mean Y) := by
  funext w
  unfold standardized
  ring

lemma standard_first {Ω:Type} [Fintype Ω] [Nonempty Ω](cl:CumulantLaws)(Y:Ω→ℝ):
    cumulant (standardized Y) 1=0 := by
  rw [cl.first,standard_affine]
  unfold mean
  change expect (fun w=>_ * Y w + -(_ * expect Y))=0
  rw [expect_affine]
  ring

lemma standard_affine_cumulant {Ω:Type} [Fintype Ω] [Nonempty Ω](cl:CumulantLaws)
    (Y:Ω→ℝ)(r:ℕ)(hr:2≤r):
    cumulant (standardized Y) r=((Real.sqrt (variance Y))⁻¹)^r*cumulant Y r := by
  rw [standard_affine]
  change cumulant (fun w=>_ * Y w + -(_ * mean Y)) r=_
  exact cl.affine Ω Y _ _ r hr

lemma standard_second {Ω:Type} [Fintype Ω] [Nonempty Ω](cl:CumulantLaws)(Y:Ω→ℝ)
    (hv:0<variance Y):cumulant (standardized Y) 2=1 := by
  rw [standard_affine_cumulant cl Y 2 (by decide),cl.second,inv_pow,Real.sq_sqrt hv.le,inv_mul_cancel₀ hv.ne']

def Z (n:ℕ):Table n→ℝ := standardized (@X n)

lemma normalized_first (cl:CumulantLaws){n:ℕ}(hn:0<n):cumulant (Z n) 1=0 := by
  haveI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  exact standard_first cl _

lemma normalized_second (cl:CumulantLaws)(br:BrockwellVarianceLaw){n:ℕ}(hn:100≤n):
    cumulant (Z n) 2=1 := by
  haveI : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  exact standard_second cl _ ((by positivity : 0<((n:ℝ)/2)^2).trans_le (variance_bound br hn))

theorem normalized_cumulant_bound (law:UniformCylinderLaw)(cl:CumulantLaws)(br:BrockwellVarianceLaw)
    (r:ℕ)(hr:3≤r):
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,100≤n →
      |cumulant (Z n) r|≤C*(1/(n:ℝ))^(r-2) := by
  obtain ⟨C,hC,hbound⟩:=cumulant_quadratic law cl r (by omega)
  refine ⟨C*2^r,by positivity,?_⟩
  intro n hn
  have hn0:0<n:=by omega
  haveI : Nonempty (Fin n):=⟨⟨0,hn0⟩⟩
  have hnR : 0<(n:ℝ):=by positivity
  have hs : (n:ℝ)/2≤Real.sqrt (variance (@X n)) := sigma_bound br hn
  have hs0 : 0<Real.sqrt (variance (@X n)) := (by positivity : 0<(n:ℝ)/2).trans_le hs
  have hi : (Real.sqrt (variance (@X n)))⁻¹ ≤ 2/(n:ℝ) := by
    calc
      _ ≤ ((n:ℝ)/2)⁻¹ := inv_anti₀ (by positivity) hs
      _ = _ := by rw [inv_div]
  unfold Z
  rw [standard_affine_cumulant cl _ r (by omega),abs_mul,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2/(n:ℝ))^r*(C*(n:ℝ)^2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hi r) (hbound n hn0) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [div_pow,show (n:ℝ)^r=(n:ℝ)^(r-2)*(n:ℝ)^2 by rw [←pow_add]; congr 1 <;> omega,one_div,inv_pow]
      field_simp

#print axioms variance_bound
#print axioms normalized_cumulant_bound
end StrausWilf
