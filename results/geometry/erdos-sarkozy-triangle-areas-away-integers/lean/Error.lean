import Encoding
namespace TriangleArea
open Finset
noncomputable section
lemma errRow_bound (p B n i : ℕ) (hp:0<p) (hB:1<B) {g : ℕ→ℕ→ℤ}
    (hi:i<n) (C : ℝ) (hC:0≤C)
    (hg : ∀ i<n,∀ j<n,|(g i j:ℝ)|≤C) :
    |errRow p B n g i|≤C/((p:ℝ)*((B:ℝ)-1)) := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hB' : (1:ℝ)<B := by exact_mod_cast hB
  unfold errRow
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc (∑ h∈range (n-i-1), |(g i (i+h+1):ℝ)*(1/(B:ℝ))^(h+1)/(p:ℝ)|) ≤
      ∑ h∈range (n-i-1), C*((1/(B:ℝ))^(h+1))/(p:ℝ) := by
        apply sum_le_sum
        intro h hh
        have hhi : i+h+1<n := by have := mem_range.mp hh; omega
        rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤(1/(B:ℝ))^(h+1)),abs_of_pos hp']
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hg _ hi _ hhi) (by positivity)) hp'.le
    _ = C/(p:ℝ)*Y (B:ℝ) (n-i-1) := by
      unfold Y
      rw [mul_sum]
      apply sum_congr rfl
      intro h hh
      ring
    _ ≤ _ := by
      have H := (Y_bound hB' (n-i-1)).le
      calc C/(p:ℝ)*Y (B:ℝ) (n-i-1) ≤ C/(p:ℝ)*(1/((B:ℝ)-1)) :=
        mul_le_mul_of_nonneg_left H (div_nonneg hC hp'.le)
      _ = _ := by
        field_simp [hp'.ne',sub_ne_zero.mpr hB'.ne']
        <;> ring
lemma err_bound (p B n : ℕ) (hp:0<p) (hB:1<B) {g : ℕ→ℕ→ℤ}
    (C : ℝ) (hC:0≤C) (hg : ∀ i<n,∀ j<n,|(g i j:ℝ)|≤C) :
    |errSum p B n g|≤C*n/((p:ℝ)*((B:ℝ)-1)) := by
  unfold errSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc (∑ i∈range n,|errRow p B n g i|) ≤ ∑ i∈range n,C/((p:ℝ)*((B:ℝ)-1)) := by
        exact sum_le_sum fun i hi=>errRow_bound p B n i hp hB (mem_range.mp hi) C hC hg
    _ = _ := by simp; ring
lemma coeff_bound {p n : ℕ} (a b c d : ℕ→ℤ)
    (ha : ∀ i<n,0≤a i ∧ a i≤(p:ℤ)-1)
    (hb : ∀ i<n,0≤b i ∧ b i≤(p:ℤ)-1)
    (hc : ∀ i<n,0≤c i ∧ c i≤(p:ℤ)-1)
    (hd : ∀ i<n,0≤d i ∧ d i≤(p:ℤ)-1) :
    ∀ i<n,∀ j<n,|(coef a b c d i j:ℝ)|≤((p:ℝ)-1)^2 := by
  intro i hi j hj
  have h1 : (0:ℝ)≤a i ∧ (a i:ℝ)≤(p:ℝ)-1 := by exact_mod_cast ha i hi
  have h2 : (0:ℝ)≤b j ∧ (b j:ℝ)≤(p:ℝ)-1 := by exact_mod_cast hb j hj
  have h3 : (0:ℝ)≤c i ∧ (c i:ℝ)≤(p:ℝ)-1 := by exact_mod_cast hc i hi
  have h4 : (0:ℝ)≤d j ∧ (d j:ℝ)≤(p:ℝ)-1 := by exact_mod_cast hd j hj
  have H1 : (a i:ℝ)*(d j:ℝ)≤((p:ℝ)-1)^2 := by
    rw [pow_two]
    exact mul_le_mul h1.2 h4.2 h4.1 (h1.1.trans h1.2)
  have H2 : (c i:ℝ)*(b j:ℝ)≤((p:ℝ)-1)^2 := by
    rw [pow_two]
    exact mul_le_mul h3.2 h2.2 h2.1 (h3.1.trans h3.2)
  have h1' := mul_nonneg h1.1 h4.1
  have h2' := mul_nonneg h3.1 h2.1
  unfold coef
  push_cast
  rw [abs_le]
  constructor <;> linarith
theorem encoded_pair (p b n : ℕ) (hp:0<p) (hb:0<b) (hB:1<p*b)
    (a c d f : ℕ→ℤ)
    (ha : ∀ i<n,0≤a i ∧ a i≤(p:ℤ)-1)
    (hc : ∀ i<n,0≤c i ∧ c i≤(p:ℤ)-1)
    (hd : ∀ i<n,0≤d i ∧ d i≤(p:ℤ)-1)
    (hf : ∀ i<n,0≤f i ∧ f i≤(p:ℤ)-1) :
    ∃ z:ℤ, ∃ E:ℝ, |E|≤((p:ℝ)-1)^2*n/((p:ℝ)*(((p*b:ℕ):ℝ)-1)) ∧
      det (encode p (p*b) n a c) (encode p (p*b) n d f)/2 =
      (z:ℝ)+(diagSum n (coef a c d f):ℝ)/(p:ℝ)+E := by
  let g := coef a c d f
  refine ⟨intSum p b n g,errSum p (p*b) n g,err_bound p (p*b) n hp hB _ (sq_nonneg _)
    (coeff_bound a c d f ha hc hd hf),?_⟩
  rw [half_det_sum,code_split p b n hp hb]
end
end TriangleArea
