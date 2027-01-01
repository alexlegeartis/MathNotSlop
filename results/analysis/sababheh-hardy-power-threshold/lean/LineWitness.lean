import Inversion
import Weights
import Mixture
import Dyadic
import BlockLower
namespace HardyPower
open Filter Topology MeasureTheory Real Set
open scoped ENNReal
noncomputable section
def scale (j:ℕ) : ℝ := ((2:ℝ)^j)⁻¹
def lineK (j:ℕ) := G (scale j)
lemma scale_pos (j:ℕ) : 0<scale j := by unfold scale;positivity
lemma lineK_int (j:ℕ) : Integrable (lineK j) volume := G_integrable (scale_pos _)
lemma lineK_L1 (j:ℕ) : L1norm volume (lineK j)=π := G_L1 (scale_pos _)
lemma lineK_re (Inv:InversionInput) (j:ℕ) (ξ:ℝ) : 0≤(FT volume (lineK j) ξ).re := by
  rw [lineK,G_transform Inv (scale_pos _)]
  exact φ_nonneg _ _ (scale_pos _).le
lemma lineK_zero (Inv:InversionInput) (j:ℕ) {ξ:ℝ} (hξ:ξ<0) : FT volume (lineK j) ξ=0 := by
  rw [lineK,G_transform Inv (scale_pos _),φ_neg hξ.le]
lemma lineK_block (Inv:InversionInput) (j:ℕ) {ξ:ℝ} (hξ:ξ∈Ico ((2:ℝ)^j) (2^(j+1))) :
    2*π*exp (-2)≤(FT volume (lineK j) ξ).re := by
  have N : 0<(2:ℝ)^j := by positivity
  have hξp : 0<ξ := N.trans_le hξ.1
  have H1 : 1≤scale j*ξ := by
    unfold scale
    rw [inv_mul_eq_div,le_div_iff₀ N,one_mul]
    exact hξ.1
  have H2 : scale j*ξ≤2 := by
    unfold scale
    rw [inv_mul_eq_div,div_le_iff₀ N]
    have H := hξ.2
    change ξ < (2:ℝ)^(j+1) at H
    rw [pow_succ] at H
    linarith
  rw [lineK,G_transform Inv (scale_pos _),φ_pos hξp.le,Complex.ofReal_re]
  calc
    _ ≤ (2*π)*exp (-(scale j*ξ)) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg H2)) (by positivity)
    _ = (2*π)*1*exp (-(scale j*ξ)) := by ring
    _ ≤ (2*π)*(scale j*ξ)*exp (-(scale j*ξ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H1 (by positivity)) (by positivity)
    _ = _ := by ring

theorem line_witness (Inv:InversionInput) : ∃ f:ℝ→ℂ, Hline f ∧ ∀ a:ℝ,0<a → a<1 → lPower a f=∞ := by
  obtain ⟨c,hc,hs,hd⟩:=HardySupport.weights
  let f := mix c lineK
  have Hc : ∀j,0≤c j := fun j=>(hc j).le
  have Hb : ∀j,L1norm volume (lineK j)≤π := fun j=>(lineK_L1 j).le
  refine ⟨f,⟨mix_integrable lineK_int Hc hs Hb,?_⟩,?_⟩
  · intro ξ hξ
    exact mix_FT_zero lineK_int Hc hs Hb ξ (fun j=>lineK_zero Inv j hξ)
  · intro a ha ha1
    unfold lPower
    apply HardySupport.dyadic_continuous (b:=fun j=>c j^a) (K:=(2*π*exp (-2))^a/2)
      (fun j=>Real.rpow_nonneg (Hc j) _) (hd a ha ha1) (by positivity)
    intro j ξ hξ
    have H := mix_FT_ge lineK_int Hc hs Hb ξ (fun i=>lineK_re Inv i ξ) j
    have H0 : (2*π*exp (-2))*c j≤c j*(FT volume (lineK j) ξ).re := by
      rw [mul_comm (2*π*exp (-2))]; exact mul_le_mul_of_nonneg_left (lineK_block Inv j hξ) (Hc j)
    have H' : (2*π*exp (-2))*c j≤‖FT volume f ξ‖ := H0.trans H
    unfold lTerm
    apply block_term_lower ha (Hc j) (by positivity) H' ((by positivity : 0<(2:ℝ)^j).trans_le hξ.1) (by positivity)
    have E:=hξ.2
    change ξ < (2:ℝ)^(j+1) at E
    rw [pow_succ] at E
    linarith
end
end HardyPower
