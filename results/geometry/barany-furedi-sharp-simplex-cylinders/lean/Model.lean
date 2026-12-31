import RegularLower
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def basisVec {n : ℕ} (i : Fin n) : V n := EuclideanSpace.single i 1
def ones (n : ℕ) : V n := ∑ i : Fin n,basisVec i

theorem basis_inner {n : ℕ} (i j : Fin n) : ⟪basisVec i,basisVec j⟫_ℝ=(if i=j then 1 else 0) := by
  simp [basisVec,EuclideanSpace.inner_single_left,PiLp.single_apply]

theorem basis_ones {n : ℕ} (i : Fin n) : ⟪basisVec i,ones n⟫_ℝ=1 := by
  simp [ones,inner_sum,basis_inner]

theorem ones_basis {n : ℕ} (i : Fin n) : ⟪ones n,basisVec i⟫_ℝ=1 := by rw [real_inner_comm,basis_ones]

theorem ones_inner (n : ℕ) : ⟪ones n,ones n⟫_ℝ=(n:ℝ) := by
  change ⟪∑ i : Fin n,basisVec i,ones n⟫_ℝ=(n:ℝ)
  rw [sum_inner]
  simp [basis_ones]

-- Explicit coordinates, in precisely n dimensions. The scalar identities
-- below use the parameter reduction suggested by III-1545.
def qa (n : ℕ) : ℝ := (Real.sqrt (n:ℝ))⁻¹
def aa (n : ℕ) : ℝ := Real.sqrt (((n:ℝ)+1)/(n:ℝ))
def ba (n : ℕ) : ℝ := (qa n-aa n)/(n:ℝ)

theorem parameters {n : ℕ} (hn : 0<n) :
  (n:ℝ)*(qa n)^2=1 ∧ (n:ℝ)*(aa n)^2=(n:ℝ)+1 ∧ aa n+(n:ℝ)*ba n=qa n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hsq := Real.sq_sqrt hn'.le
  have hp := Real.sqrt_pos.2 hn'
  refine ⟨?_,?_,?_⟩
  · unfold qa; rw [inv_pow,hsq]; field_simp
  · unfold aa; rw [Real.sq_sqrt (by positivity)]; field_simp
  · unfold ba; field_simp <;> ring

theorem parameter_products {n : ℕ} (hn : 0<n) :
    2*aa n*ba n+(n:ℝ)*(ba n)^2= -(1/(n:ℝ)) ∧
      (aa n)^2+2*aa n*ba n+(n:ℝ)*(ba n)^2=1 ∧
      -(qa n)*(aa n+(n:ℝ)*ba n)= -(1/(n:ℝ)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨hq,ha,hb⟩:=parameters hn
  have H := congrArg (fun x:ℝ=>x^2) hb
  have e : (n:ℝ)*(2*aa n*ba n+(n:ℝ)*(ba n)^2)= -1 := by
    have H' := congrArg (fun x:ℝ=>x*(n:ℝ)) H
    nlinarith [H']
  have he : 2*aa n*ba n+(n:ℝ)*(ba n)^2= -(1/(n:ℝ)) := by
    apply (mul_left_cancel₀ hn'.ne')
    rw [e]; field_simp
  refine ⟨he,?_,?_⟩
  · apply (mul_left_cancel₀ hn'.ne'); nlinarith [e,ha]
  · rw [hb]; apply (mul_left_cancel₀ hn'.ne'); field_simp [hn'.ne']; nlinarith [hq]

def regularVec (n : ℕ) : Fin (n+1)→V n := Fin.cases (-(qa n)•ones n) (fun i=>aa n•basisVec i+ba n•ones n)

theorem regularVec_gram {n : ℕ} (hn : 0<n) (i j : Fin (n+1)) :
    ⟪regularVec n i,regularVec n j⟫_ℝ=(if i=j then 1 else -(1/(n:ℝ))) := by
  obtain ⟨hq,ha,hb⟩:=parameters hn
  obtain ⟨he,hd,hq'⟩:=parameter_products hn
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      simp only [regularVec,Fin.cases_zero,if_pos rfl,real_inner_smul_left,real_inner_smul_right,ones_inner]
      calc _ = (n:ℝ)*(qa n)^2 := by ring
           _ = _ := hq
    | succ j =>
      simp only [regularVec,Fin.cases_zero,Fin.cases_succ,if_neg (Fin.succ_ne_zero j).symm,inner_add_right,real_inner_smul_left,real_inner_smul_right,ones_inner,ones_basis]
      calc _ = -(qa n)*(aa n+(n:ℝ)*ba n) := by ring
           _ = _ := hq'
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      simp only [regularVec,Fin.cases_zero,Fin.cases_succ,if_neg (Fin.succ_ne_zero i),inner_add_left,real_inner_smul_left,real_inner_smul_right,ones_inner,basis_ones]
      calc _ = -(qa n)*(aa n+(n:ℝ)*ba n) := by ring
           _ = _ := hq'
    | succ j =>
      simp only [regularVec,Fin.cases_succ,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,basis_inner,basis_ones,ones_basis,ones_inner,Fin.succ_inj]
      by_cases h : i=j
      · simp only [if_pos h]
        calc _ = (aa n)^2+2*aa n*ba n+(n:ℝ)*(ba n)^2 := by ring
             _ = _ := hd
      · simp only [if_neg h]
        calc _ = 2*aa n*ba n+(n:ℝ)*(ba n)^2 := by ring
             _ = _ := he

-- V-1550 support: convert a family with exact Gram entries to the finite set.
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]
theorem regular_of_family {n : ℕ} (v : Fin (n+1) → E)
    (diag : ∀ i, ⟪v i,v i⟫_ℝ = 1)
    (side : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -(1/(n:ℝ))) :
    RegularGram (univ.image v) n := by
  have inj : Function.Injective v := by
    intro i j e
    by_contra hij
    have h := side i j hij
    rw [e, diag] at h
    have h0 : 0 ≤ 1/(n:ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
    linarith
  refine ⟨by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin], ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simpa [sq,real_inner_self_eq_norm_sq] using diag i
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact side i j (fun e => h (congrArg v e))
theorem euclidean_regular (n : ℕ) (hn : 0<n) : ∃ s : Finset (V n),RegularGram s n := by
  classical
  refine ⟨univ.image (regularVec n),regular_of_family (regularVec n) ?_ ?_⟩
  · intro i; simpa using regularVec_gram hn i i
  · intro i j hij; simpa [hij] using regularVec_gram hn i j

theorem euclidean_sharp (n k : ℕ) (hn : 0<n) (hk : k≤n) :
    ∃ s : Finset (V n),RegularGram s n ∧ (0:V n)∈hull s ∧
      (∀ z,Sparse s k z → A n k≤sq z) ∧ ∃ z,Sparse s k z ∧ sq z=A n k := by
  classical
  obtain ⟨s,hs⟩:=euclidean_regular n hn
  exact ⟨s,hs,regular_center hn hs,fun z hz=>regular_lower hn hk hs hz,regular_achieves hn hk hs⟩
end BF
