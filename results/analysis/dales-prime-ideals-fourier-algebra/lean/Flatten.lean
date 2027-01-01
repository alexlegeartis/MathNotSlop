import Model
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.GeomSum
open Set Filter Topology
namespace Dales
noncomputable section
variable {Γ B : Type*} [AddCommGroup Γ] [NormedCommRing B] [NormedAlgebra ℂ B]
variable (D : Data Γ B)
theorem flatten_raw {s : B} {c C η : ℝ} (hc : 0<c) (hC : c≤C)
    (hη : 0<η) (hu : ¬IsUnit s)
    (hs : ∀ γ, ∃ t : ℝ, c≤t ∧ t≤C ∧ D.ev s γ=(t:ℂ)) :
    ∃ u : B, ¬IsUnit u ∧ ∀ γ, ∃ t : ℝ, 1≤t ∧ t≤1+η ∧ D.ev u γ=(t:ℂ) := by
  have Cpos : 0<C := hc.trans_le hC
  let ρ : ℝ := 1-c/C
  have hr0 : 0≤ρ := by dsimp [ρ]; rw [sub_nonneg]; exact (div_le_iff₀ Cpos).2 (by simpa using hC)
  have hr1 : ρ<1 := by dsimp [ρ]; linarith [div_pos hc Cpos]
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  obtain ⟨L,hL⟩ := (eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show (0:ℝ)<η/(1+η) by positivity))))
  have hsmall : ρ^L < η/(1+η) := hL L (le_refl _)
  let d : ℝ := 1-ρ^L
  have hd : 0<d := by dsimp [d]; have H : η/(1+η)<1 := (div_lt_iff₀ (by linarith)).2 (by linarith); linarith
  let v : B := 1-((1/C : ℝ):ℂ) • s
  let u : B := (((1/d : ℝ):ℂ)) • (1-v^L)
  have hfac : 1-v^L = ((1/C : ℝ):ℂ) • s * ∑ i ∈ Finset.range L, v^i := by
    have H := mul_geom_sum v L
    have Hv : (1-v)=((1/C : ℝ):ℂ) • s := by dsimp [v]; abel
    rw [← Hv]
    calc
      1-v^L = -(v^L-1) := by abel
      _ = -((v-1)*∑ i ∈ Finset.range L, v^i) := by rw [H]
      _ = (1-v)*∑ i ∈ Finset.range L, v^i := by ring
  have hnot : ¬IsUnit u := by
    intro h
    have hf : u = s * ((((1/d : ℝ):ℂ)*((1/C : ℝ):ℂ)) • ∑ i ∈ Finset.range L, v^i) := by
      dsimp only [u]
      rw [hfac,smul_mul_assoc,smul_smul,mul_comm _ (∑ i ∈ Finset.range L, v^i),mul_smul_comm]
      rw [mul_comm s]
    rw [hf] at h
    exact hu (isUnit_of_mul_isUnit_left h)
  refine ⟨u,hnot,?_⟩
  intro γ
  obtain ⟨t,ht,htC,he⟩ := hs γ
  let z : ℝ := 1-t/C
  have hz0 : 0≤z := by dsimp [z]; rw [sub_nonneg]; exact (div_le_iff₀ Cpos).2 (by simpa using htC)
  have hzr : z≤ρ := by dsimp [z,ρ]; gcongr
  have hpow := pow_le_pow_left₀ hz0 hzr L
  have hg : 0≤z^L := pow_nonneg hz0 _
  refine ⟨(1-z^L)/d,?_,?_,?_⟩
  · rw [le_div_iff₀ hd]; dsimp [d]; linarith
  · rw [div_le_iff₀ hd]
    have H := (lt_div_iff₀ (show 0<1+η by positivity)).1 hsmall
    dsimp [d]; nlinarith
  · have hv : D.ev v γ=(z:ℂ) := by
      simp only [v,ev_sub,ev_one,ev_smul,he,z,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one]
      ring
    simp only [u,ev_smul,ev_sub,ev_one,ev_pow,hv,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_sub,Complex.ofReal_pow]
    ring
theorem flatten {μ : B} {c η : ℝ} (hc : 0<c) (hη : 0<η)
    (hμ : ¬IsUnit μ) (hl : ∀ γ, c≤‖D.ev μ γ‖) :
    ∃ u : B, ¬IsUnit u ∧ ∀ γ, ∃ t : ℝ, 1≤t ∧ t≤1+η ∧ D.ev u γ=(t:ℂ) := by
  obtain ⟨μ',hμ'⟩ := D.star_exists μ
  have hs : ¬IsUnit (μ*μ') := fun h => hμ (isUnit_of_mul_isUnit_left h)
  have hC : c^2 ≤ ‖μ‖^2 := by gcongr; exact (hl 0).trans (D.norm_ev μ 0)
  apply flatten_raw D (c:=c^2) (C:=‖μ‖^2) (by positivity) hC hη hs
  intro γ
  refine ⟨‖D.ev μ γ‖^2,by gcongr; exact hl γ, by gcongr; exact D.norm_ev μ γ,?_⟩
  rw [ev_mul,hμ']
  change D.ev μ γ * (starRingEnd ℂ) (D.ev μ γ) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
end
end Dales
