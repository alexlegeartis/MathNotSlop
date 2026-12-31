import Grid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace Katai
noncomputable section

-- Standard covering-exponent characterization of upper box dimension:
-- infimum of s≥0 for which fixed-width ε interval covering numbers are O(ε^{-s}).
-- This gives the usual upper Minkowski/box dimension on bounded subsets of the real line.
def CoverExponents (E : Set ℝ) : Set ℝ :=
  {s | 0≤s ∧ ∃ C : ℝ,0<C ∧ ∃ r : ℝ,0<r ∧
    ∀ ε : ℝ,0<ε → ε≤r → ∃ F : Finset ℝ,Covers E ε F ∧ (F.card:ℝ)≤C*ε^(-s)}

def upperBoxDim (E : Set ℝ) : ℝ := sInf (CoverExponents E)

def gridExponent (N : ℕ) : ℝ := Real.log ((N-1:ℕ):ℝ)/Real.log (N:ℝ)

theorem grid_exponent_bounds {N : ℕ} (hN : 2≤N) : 0≤gridExponent N ∧ gridExponent N<1 := by
  have hN1 : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hsub1 : (1:ℝ)≤((N-1:ℕ):ℝ) := by exact_mod_cast (show 1≤N-1 by omega)
  have hlt : ((N-1:ℕ):ℝ)<(N:ℝ) := by exact_mod_cast (Nat.sub_lt (show 0<N by omega) (by norm_num : 0<1))
  have hp := Real.log_pos hN1
  unfold gridExponent
  exact ⟨div_nonneg (Real.log_nonneg hsub1) hp.le,(div_lt_one hp).mpr (Real.log_lt_log (by linarith) hlt)⟩

theorem grid_exp_eq {N : ℕ} (hN : 2≤N) :
    (N:ℝ)^(gridExponent N)=((N-1:ℕ):ℝ) := by
  have hN1 : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hNp : 0<(N:ℝ) := by linarith
  have hsub : 0<((N-1:ℕ):ℝ) := by exact_mod_cast (show 0<N-1 by omega)
  rw [Real.rpow_def_of_pos hNp]
  unfold gridExponent
  rw [show Real.log (N:ℝ)*(Real.log ((N-1:ℕ):ℝ)/Real.log (N:ℝ))=Real.log ((N-1:ℕ):ℝ) by
      field_simp [Real.log_pos hN1 |>.ne']]
  exact Real.exp_log hsub

theorem grid_pow_exp {N : ℕ} (hN : 2≤N) (j : ℕ) :
    ((N:ℝ)^j)^(gridExponent N)=((N-1:ℕ):ℝ)^j := by
  have hp : 0≤(N:ℝ) := Nat.cast_nonneg _
  rw [←Real.rpow_natCast_mul hp j, mul_comm,Real.rpow_mul_natCast hp,grid_exp_eq hN]

-- For every positive target scale ≤M, choose a grid depth whose width is at
-- most the target, with reciprocal scale not more than N times the target's.
theorem locate_scale {M ε : ℝ} (hM : 0<M) (hε : 0<ε) (hεM : ε≤M)
    {N : ℕ} (hN : 2≤N) :
    ∃ j : ℕ,gridWidth M N j≤ε ∧ (N:ℝ)^j≤(N:ℝ)*M/ε := by
  have hN1 : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hp : 0<(N:ℝ) := by linarith
  have hex : ∃ j : ℕ,M/ε≤(N:ℝ)^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (M/ε) hN1
    exact ⟨j,hj.le⟩
  let j := Nat.find hex
  have hj : M/ε≤(N:ℝ)^j := Nat.find_spec hex
  have hpow : 0<(N:ℝ)^j := pow_pos hp _
  refine ⟨j,?_,?_⟩
  · unfold gridWidth
    apply (div_le_iff₀ hpow).mpr
    have hh := (div_le_iff₀ hε).mp hj
    nlinarith only [hh]
  · by_cases hj0 : j=0
    · rw [hj0,pow_zero]
      apply (le_div_iff₀ hε).mpr
      have hh := mul_le_mul_of_nonneg_right hN1.le hM.le
      linarith
    · have hpred : j-1<j := Nat.sub_lt (Nat.pos_of_ne_zero hj0) (by norm_num)
      have h := lt_of_not_ge (Nat.find_min hex (m:=j-1) hpred)
      have hj' : j=(j-1)+1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)).symm
      have h1 : (N:ℝ)^(j-1)<M/ε := h
      have h2 := mul_lt_mul_of_pos_left h1 hp
      rw [←pow_succ',←hj',←mul_div_assoc] at h2
      exact h2.le

theorem enlarge_cover {E : Set ℝ} {s ε : ℝ} {F : Finset ℝ} (h : s≤ε)
    (hc : Covers E s F) : Covers E ε F := by
  intro x hx
  obtain ⟨a,ha,hx'⟩ := hc x hx
  exact ⟨a,ha,hx'.1,hx'.2.trans (add_le_add_right h a)⟩

theorem grid_cover_exponent {E : Set ℝ} {M c : ℝ} (hM : 0<M) (hE : E⊆Icc 0 M)
    (por : UniformPorous E M c) {N : ℕ} (hN : 2≤N)
    (hsmall : (N:ℝ)⁻¹<c/3) :
    gridExponent N∈CoverExponents E := by
  have hs := grid_exponent_bounds hN
  let s := gridExponent N
  have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  refine ⟨hs.1,((N:ℝ)*M)^s,Real.rpow_pos_of_pos (mul_pos hp hM) _,M,hM,?_⟩
  intro ε hε hεM
  obtain ⟨j,hj,hpow⟩ := locate_scale hM hε hεM hN
  obtain ⟨F,hF,hcov,_⟩ := level_covers hM hE por hN hsmall j
  refine ⟨F,enlarge_cover hj hcov,?_⟩
  have hcast : (F.card:ℝ)≤((N-1:ℕ):ℝ)^j := by exact_mod_cast hF
  calc
    _ ≤ ((N-1:ℕ):ℝ)^j := hcast
    _ = ((N:ℝ)^j)^s := (grid_pow_exp hN j).symm
    _ ≤ ((N:ℝ)*M/ε)^s := Real.rpow_le_rpow (pow_nonneg hp.le _) hpow hs.1
    _ = _ := by
      rw [Real.div_rpow (mul_nonneg hp.le hM.le) hε.le,Real.rpow_neg hε.le]
      rfl

theorem upper_box_from_grid {E : Set ℝ} {M c : ℝ} (hM : 0<M) (hE : E⊆Icc 0 M)
    (por : UniformPorous E M c) {N : ℕ} (hN : 2≤N)
    (hsmall : (N:ℝ)⁻¹<c/3) :
    upperBoxDim E≤gridExponent N ∧ gridExponent N<1 := by
  have he := grid_cover_exponent hM hE por hN hsmall
  have hb : BddBelow (CoverExponents E) := ⟨0,fun _ h=>h.1⟩
  exact ⟨csInf_le hb he,(grid_exponent_bounds hN).2⟩

theorem dyadic_exponent_eq (m : ℕ) (hm : 1≤m) :
    gridExponent (2^m)=Real.log ((2:ℝ)^m-1)/((m:ℝ)*Real.log 2) := by
  have hN : 1≤(2:ℕ)^m := Nat.one_le_pow m 2 (by norm_num)
  unfold gridExponent
  rw [Nat.cast_sub hN,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

#print axioms upper_box_from_grid
end
end Katai
