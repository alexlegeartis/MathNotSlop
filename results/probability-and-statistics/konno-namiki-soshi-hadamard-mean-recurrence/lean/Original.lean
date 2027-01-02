import RealCoin

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix
namespace KNS

def sourceMean (a b : ℝ) (φ : Vec) : ℝ :=
  -a*(Complex.normSq (φ 0)-Complex.normSq (φ 1))-b*((conj (φ 0)*φ 1+φ 0*conj (φ 1)).re)

def balanced : Vec := ![((1/Real.sqrt 2:ℝ):ℂ),((1/Real.sqrt 2:ℝ):ℂ)]

theorem balanced_sq : (1/Real.sqrt 2)^2=1/2 := by
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  field_simp [hp.ne']; nlinarith

theorem balanced_norm : ∑ i,Complex.normSq (balanced i)=1 := by
  rw [Fin.sum_univ_two]
  let t : ℝ := 1/Real.sqrt 2
  change Complex.normSq (t:ℂ)+Complex.normSq (t:ℂ)=1
  simp only [Complex.normSq_ofReal]
  have ht : t^2=1/2 := balanced_sq
  nlinarith

theorem sourceMean_balanced (a b : ℝ) : sourceMean a b balanced= -b := by
  let t : ℝ := 1/Real.sqrt 2
  change -a*(Complex.normSq (t:ℂ)-Complex.normSq (t:ℂ))-b*((conj (t:ℂ)*(t:ℂ)+(t:ℂ)*conj (t:ℂ)).re)= -b
  simp only [sub_self,mul_zero,zero_sub,Complex.conj_ofReal,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  have ht : t^2=1/2 := balanced_sq
  rw [←pow_two,ht]; ring

theorem original_coefficients (n : ℕ) (a b : ℝ)
    (h : ∀ φ : Vec, (∑ i,Complex.normSq (φ i))=1 → mean hadamard n φ=sourceMean a b φ) :
    a=A hadamard n ∧ b=B hadamard n := by
  have H := h (![1,0] : Vec) (by simp [Fin.sum_univ_two])
  have H' := hadamard_mean n (![1,0] : Vec)
  change mean hadamard n (![1,0] : Vec)=sourceMean (A hadamard n) (B hadamard n) (![1,0] : Vec) at H'
  rw [H'] at H
  have ha : a=A hadamard n := by simpa [sourceMean,Complex.normSq] using H.symm
  have K := h balanced balanced_norm
  have K' := hadamard_mean n balanced
  change mean hadamard n balanced=sourceMean (A hadamard n) (B hadamard n) balanced at K'
  rw [K',sourceMean_balanced,sourceMean_balanced] at K
  exact ⟨ha,neg_inj.mp K.symm⟩

-- Literal 2003 question in the source's coefficient normalization.
theorem original_conjecture (a b : ℕ→ℝ)
    (h : ∀ n : ℕ,1≤n→∀ φ : Vec, (∑ i,Complex.normSq (φ i))=1 →
      mean hadamard n φ=sourceMean (a n) (b n) φ) (n : ℕ) (hn : 1≤n) :
    b (n+1)=a n+1 := by
  have ha := (original_coefficients n (a n) (b n) (h n hn)).1
  have hb := (original_coefficients (n+1) (a (n+1)) (b (n+1)) (h (n+1) (by omega))).2
  rw [ha,hb,recurrence]; ring
end KNS
