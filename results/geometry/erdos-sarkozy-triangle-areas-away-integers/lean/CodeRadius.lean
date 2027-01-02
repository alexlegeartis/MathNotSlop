import Encoding
namespace TriangleArea
open Finset
noncomputable section
lemma encode_radius (p B d : ℕ) (hp:0<p) (hB:2≤B) (hpB:p≤B)
    (a b : ℕ→ℤ) (ha : ∀ i<d,0≤a i ∧ a i≤(p:ℤ)-1)
    (hb : ∀ i<d,0≤b i ∧ b i≤(p:ℤ)-1) :
    radius (encode p B d a b)≤(B:ℝ)^d+4 := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hB' : (2:ℝ)≤B := by exact_mod_cast hB
  have hpB' : (p:ℝ)≤B := by exact_mod_cast hpB
  have ha0 (i : ℕ) (hi:i<d) : (0:ℝ)≤a i ∧ (a i:ℝ)≤(B:ℝ)-1 := by
    have H : (0:ℝ)≤a i ∧ (a i:ℝ)≤(p:ℝ)-1 := by exact_mod_cast ha i hi
    exact ⟨H.1,H.2.trans (by linarith)⟩
  have hb0 (i : ℕ) (hi:i<d) : (0:ℝ)≤b i ∧ (b i:ℝ)≤(p:ℝ) := by
    have H : (0:ℝ)≤b i ∧ (b i:ℝ)≤(p:ℝ)-1 := by exact_mod_cast hb i hi
    exact ⟨H.1,H.2.trans (by linarith)⟩
  have x0 : 0≤xcode B d a := sum_nonneg fun i hi=>mul_nonneg (ha0 _ (mem_range.mp hi)).1 (by positivity)
  have xB : xcode B d a≤(B:ℝ)^d-1 := by
    unfold xcode
    calc _ ≤ ∑i∈range d,((B:ℝ)-1)*(B:ℝ)^i :=
      sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (ha0 i (mem_range.mp hi)).2 (by positivity)
      _ = _ := by rw [←mul_sum,mul_comm,geom_sum_mul]
  let S := ∑ i∈range d,(1/(B:ℝ))^i
  have hS0 : 0≤S := sum_nonneg fun _ _=>by positivity
  have hS : S≤2 := by
    have H : S*(1-1/(B:ℝ))=1-(1/(B:ℝ))^d := geom_sum_mul_neg _ _
    have H1 : (1/(B:ℝ))≤1/2 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB'
    have h := mul_le_mul_of_nonneg_left (show 1/2≤1-1/(B:ℝ) by linarith) hS0
    rw [H] at h
    linarith [show 0≤(1/(B:ℝ))^d by positivity]
  have y0 : 0≤ycode p B d b := by
    unfold ycode
    exact mul_nonneg (by positivity) (sum_nonneg fun i hi=>mul_nonneg (hb0 _ (mem_range.mp hi)).1 (by positivity))
  have yB : ycode p B d b≤4 := by
    unfold ycode
    have HH : (∑ j∈range d,(b j:ℝ)*(1/(B:ℝ))^j) ≤ (p:ℝ)*S := by
      unfold S
      rw [mul_sum]
      exact sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right (hb0 j (mem_range.mp hj)).2 (by positivity)
    have H := mul_le_mul_of_nonneg_left HH (by positivity : 0≤2/(p:ℝ))
    have E : 2/(p:ℝ)*((p:ℝ)*S)=2*S := by field_simp
    rw [E] at H
    linarith
  apply (radius_le _).trans
  change |xcode B d a|+|ycode p B d b|≤_
  rw [abs_of_nonneg x0,abs_of_nonneg y0]
  linarith
end
end TriangleArea
