import Orthogonal
import Weights
import Mixture
import Dyadic
import BlockLower
namespace HardyPower
open Filter Topology MeasureTheory Finset Real
open scoped ENNReal BigOperators
noncomputable section
def NK (j:ℕ) : ℕ := 2*2^j
def circleK (j:ℕ) := ck (NK j)
lemma NK_pos (j:ℕ) : 0<NK j := by unfold NK; positivity
lemma circleK_int (j:ℕ) : Integrable (circleK j) μcircle := ck_integrable _
lemma circleK_L1 (j:ℕ) : L1norm μcircle (circleK j)=1 := ck_norm _ (NK_pos _)
lemma circleK_re (j:ℕ) (n:ℤ) : 0≤(FT μcircle (circleK j) (n:ℝ)).re := by
  rw [circleK,ck_fourier,Complex.ofReal_re]
  exact div_nonneg (cnt_nonneg _ _) (Nat.cast_nonneg _)
lemma circleK_zero (j:ℕ) {n:ℤ} (hn:n<0) : FT μcircle (circleK j) n=0 := by
  rw [circleK,ck_fourier,cnt_negative _ hn,zero_div,Complex.ofReal_zero]
lemma circleK_block (j n:ℕ) (hn:2^j≤n) (hn':n<NK j) :
    (1/2:ℝ)≤(FT μcircle (circleK j) (n:ℝ)).re := by
  rw [circleK,show (n:ℝ)=((n:ℤ):ℝ) by simp,ck_fourier,Complex.ofReal_re,cnt_low _ _ hn']
  rw [le_div_iff₀ (by exact_mod_cast NK_pos j)]
  unfold NK
  push_cast
  have H : ((2^j:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast hn
  push_cast at H
  linarith

theorem circle_witness : ∃ f:ℝ→ℂ, Hcircle f ∧ ∀ a:ℝ,0<a → a<1 → cPower a f=∞ := by
  obtain ⟨c,hc,hs,hd⟩:=HardySupport.weights
  let f := mix c circleK
  have Hc : ∀j,0≤c j := fun j=>(hc j).le
  have Hb : ∀j,L1norm μcircle (circleK j)≤1 := fun j=>(circleK_L1 j).le
  refine ⟨f,⟨mix_integrable circleK_int Hc hs Hb,?_⟩,?_⟩
  · intro n hn
    exact mix_FT_zero circleK_int Hc hs Hb (n:ℝ) (fun j=>circleK_zero j hn)
  · intro a ha ha1
    unfold cPower
    apply HardySupport.dyadic_discrete (b:=fun j=>c j^a) (K:=(1/2:ℝ)^a/2)
      (fun j=>Real.rpow_nonneg (Hc j) _) (hd a ha ha1) (by positivity)
    intro j k
    let n:=2^j-1+k.val+1
    have hu : 2^j≤n := by
      have H:0<(2:ℕ)^j:=by positivity
      unfold n
      omega
    have hl : n<NK j := by
      have H:=k.isLt
      have hh:0<(2:ℕ)^j:=by positivity
      unfold n NK
      omega
    have H := mix_FT_ge circleK_int Hc hs Hb (n:ℝ)
      (fun i=>by simpa using circleK_re i (n:ℤ)) j
    have H0 : (1/2:ℝ)*c j≤c j*(FT μcircle (circleK j) n).re := by
      rw [mul_comm (1/2:ℝ)]; exact mul_le_mul_of_nonneg_left (circleK_block j n hu hl) (Hc j)
    have H' : (1/2:ℝ)*c j≤‖FT μcircle f n‖ := H0.trans H
    change ENNReal.ofReal (((1/2:ℝ)^a/2)*c j^a/(2:ℝ)^j)≤ENNReal.ofReal (‖FT μcircle f (n:ℝ)‖^a/(n:ℝ))
    apply block_term_lower ha (Hc j) (by norm_num) H' (by exact_mod_cast (show 0<n from (by positivity : 0<(2:ℕ)^j).trans_le hu)) (by positivity)
    have hh:n≤NK j:=hl.le
    unfold NK at hh
    exact_mod_cast hh
end
end HardyPower
