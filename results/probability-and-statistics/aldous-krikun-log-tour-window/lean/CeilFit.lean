import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
open Filter Topology
namespace AK
noncomputable section
def countR (δ : ℝ) (m : ℕ) := ⌈(m:ℝ)/δ⌉₊
def countK (δ : ℝ) (m : ℕ) := ⌈δ*(countR δ m:ℝ)⌉₊
lemma count_le {δ : ℝ} (hd : 0 < δ) (m : ℕ) : m ≤ countK δ m := by
  apply (Nat.cast_le (α := ℝ)).mp
  have hh : (m:ℝ)/δ ≤ (countR δ m:ℝ) := Nat.le_ceil _
  exact ((div_le_iff₀ hd).mp hh).trans (by rw [mul_comm]; exact Nat.le_ceil _)

lemma ceil_fit {δ η : ℝ} {d : ℕ} {m : ℕ → ℕ} {s : ℕ → ℝ}
    (hd : 0 < δ) (he : 0 < η) (hdim : 1 ≤ d)
    (hm : Tendsto m atTop atTop) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hv : Tendsto (fun n => (m n:ℝ)/(s n)^d) atTop (𝓝 0)) :
    Tendsto (fun n => countR δ (m n)) atTop atTop ∧
    Tendsto (fun n => (countK δ (m n):ℝ)/(m n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (countR δ (m n):ℝ)/(s n)^d) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ((1+η)*(countR δ (m n):ℝ))^(1/(d:ℝ)) ≤ s n := by
  have M : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have R : Tendsto (fun n => countR δ (m n)) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (M.atTop_div_const hd)
  have RR : Tendsto (fun n => (countR δ (m n):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp R
  have A : Tendsto (fun n => (countR δ (m n):ℝ)/(m n:ℝ)) atTop (𝓝 δ⁻¹) := by
    simpa only [Function.comp_def,countR,div_eq_mul_inv,mul_comm] using
      (tendsto_nat_ceil_mul_div_atTop (inv_pos.mpr hd).le).comp M
  have B : Tendsto (fun n => (countK δ (m n):ℝ)/(countR δ (m n):ℝ)) atTop (𝓝 δ) :=
    (tendsto_nat_ceil_mul_div_atTop hd.le).comp RR
  have H := A.mul hv
  rw [mul_zero] at H
  have V : Tendsto (fun n => (countR δ (m n):ℝ)/(s n)^d) atTop (𝓝 0) := by
    refine H.congr' ?_
    filter_upwards [M.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  refine ⟨R,?_,V,?_⟩
  · have L := B.mul A
    rw [mul_inv_cancel₀ hd.ne'] at L
    refine L.congr' ?_
    filter_upwards [RR.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  · have L := V.const_mul (1+η)
    rw [mul_zero] at L
    filter_upwards [hs,L.eventually_lt_const zero_lt_one] with n hn h
    rw [← mul_div_assoc,div_lt_iff₀ (pow_pos hn d),one_mul] at h
    rw [one_div]
    exact (Real.rpow_le_rpow (by positivity) h.le (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast hn.le (by omega))

lemma choose_fractions {f : ℝ → ℝ} {a c : ℝ} (d : ℕ)
    (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 c)) (ha : c < a) :
    ∃ δ η b : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ (1+η)^(1/(d:ℝ))*f δ < b ∧ b < a := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have H : Tendsto (fun x : ℝ => (1+x)^(1/(d:ℝ))*f x) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    simpa using ((h0.const_add 1).rpow_const (Or.inr (by positivity : 0 ≤ 1/(d:ℝ)))).mul hf
  have hN : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨δ,hδ,hh⟩ := (hN.and (H.eventually_lt_const hb)).exists
  exact ⟨δ,δ,b,hδ.1,hδ.2,hδ.1,hh,hba⟩
end
end AK
