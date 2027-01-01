import Relations
import ShiftMoments
open scoped BigOperators ComplexConjugate
namespace Greenspan
noncomputable section
def wt {n : ℕ} (b : ℝ) (z : Fin n → ℂ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  w i / den b (z i)
def M {n : ℕ} (c : Fin n → ℝ) (z : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ i, (c i : ℂ)*z i^k
def negM {n : ℕ} (c : Fin n → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ i, (c i : ℂ)/z i
lemma wt_mul {n : ℕ} {b : ℝ} {z : Fin n → ℂ} {w : Fin n → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hz : ∀ i, ‖z i‖ = 1) (i : Fin n) :
    wt b z w i * den b (z i) = w i := by
  unfold wt
  field_simp [(denpos hb hb1 (hz i)).ne']
lemma wt_ne {n : ℕ} {b : ℝ} {z : Fin n → ℂ} {w : Fin n → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hz : ∀ i, ‖z i‖ = 1) (hw : w ≠ 0) : wt b z w ≠ 0 := by
  intro h; apply hw
  funext i
  rw [← wt_mul hb hb1 hz (w:=w) i,h]
  simp
lemma inv_unit {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = conj z := by
  rw [Complex.inv_def,Complex.normSq_eq_norm_sq,hz,one_pow]
  simp
lemma negM_eq_conj {n : ℕ} {c : Fin n → ℝ} {z : Fin n → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) : negM c z = conj (M c z 1) := by
  unfold negM M
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_one,map_mul,Complex.conj_ofReal,div_eq_mul_inv,inv_unit (hz i)]
lemma moment_one {n : ℕ} {b : ℝ} {z : Fin n → ℂ} {w : Fin n → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hz : ∀ i, ‖z i‖ = 1)
    (h : dependence (fun i => G b (z i)) w) : M (wt b z w) z 1 = 0 := by
  have hh := dep_fst h
  change (∑ i, w i • ((a b / den b (z i)) • z i)) = 0 at hh
  have he : (∑ i, w i • ((a b / den b (z i)) • z i)) =
    a b • (∑ i, wt b z w i • z i) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul,smul_smul,wt]
    congr 1
    ring
  rw [he] at hh
  have hc : (∑ i, wt b z w i • z i) = 0 :=
    (smul_eq_zero.mp hh).resolve_left (apos hb hb1).ne'
  simpa only [M,pow_one,Complex.real_smul] using hc
lemma moment_two {n : ℕ} {b : ℝ} {z : Fin n → ℂ} {w : Fin n → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hz : ∀ i, ‖z i‖ = 1)
    (h : dependence (fun i => G b (z i)) w) :
    (b : ℂ) * M (wt b z w) z 2 = M (wt b z w) z 0 := by
  have hs : (∑ i, wt b z w i) = b * ∑ i, wt b z w i * (z i^2).re := by
    have hh := h.1
    have he : (∑ i, w i) =
      (∑ i, wt b z w i) - b * ∑ i, wt b z w i * (z i^2).re := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← wt_mul hb hb1 hz (w:=w) i,den]
      ring
    rw [he] at hh
    linarith
  have ht : b * (∑ i, wt b z w i * (z i^2).im) = 0 := by
    rw [Finset.mul_sum, ← dep_snd h]
    apply Finset.sum_congr rfl
    intro i _
    change b * (wt b z w i * (z i^2).im) = w i * (b*(z i^2).im/den b (z i))
    unfold wt
    ring
  apply Complex.ext
  · simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      M,Complex.re_sum,pow_zero,mul_one,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] using hs.symm
  · have hh : (∑ i, (wt b z w i : ℂ).im) = 0 := by simp
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,M,
      Complex.im_sum,pow_zero,mul_one,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    simpa [hh] using ht
lemma sphere_m0 {n : ℕ} {b : ℝ} {z : Fin n → ℂ} {w : Fin n → ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hz : ∀ i, ‖z i‖ = 1)
    (h : dependence (fun i => G b (z i)) w)
    (hs : (∑ i, w i*sqNorm (G b (z i))) = 0) : M (wt b z w) z 0 = 0 := by
  have he : (∑ i, w i*sqNorm (G b (z i))) =
      (∑ i, wt b z w i) + b * ∑ i, wt b z w i*(z i^2).re := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_formula hb hb1 (hz i),wt]
    ring
  rw [he] at hs
  have hm := congrArg Complex.re (moment_two hb hb1 hz h)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    M,Complex.re_sum,pow_zero,mul_one,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at hm
  have hz0 : (∑ i, wt b z w i) = 0 := by linarith
  simpa only [M,pow_zero,mul_one,← Complex.ofReal_sum,hz0,Complex.ofReal_zero]
lemma moments_zero_imp {n : ℕ} {c : Fin n → ℝ} {z : Fin n → ℂ}
    (hi : Function.Injective z) (hz : ∀ i, ‖z i‖ = 1)
    (hn : negM c z = 0) (hp : ∀ k : ℕ, k+1<n → M c z k = 0) : c = 0 := by
  have hc := shifted_vandermonde (c:=fun i => (c i : ℂ)) hi (fun i => unit_ne (hz i)) hn hp
  funext i
  have he := congrFun hc i
  change (c i : ℂ) = 0 at he
  change c i = 0
  exact_mod_cast he
end
end Greenspan
