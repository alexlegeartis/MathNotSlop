import MomentUniform

open scoped BigOperators
namespace ErdosMultiplicity

theorem sqrt_tail_step (j : ℕ) (hj : 0<j) :
    Real.sqrt ((j:ℝ)+1)/((j:ℝ)+1)^2 ≤
      2*(1/Real.sqrt (j:ℝ)-1/Real.sqrt ((j:ℝ)+1)) := by
  let a := Real.sqrt (j:ℝ)
  let b := Real.sqrt ((j:ℝ)+1)
  have hjr : (0:ℝ)<j := by exact_mod_cast hj
  have ha : 0<a := Real.sqrt_pos.2 hjr
  have hb : 0<b := Real.sqrt_pos.2 (by positivity)
  have has : a^2=j := Real.sq_sqrt hjr.le
  have hbs : b^2=(j:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hab : a≤b := Real.sqrt_le_sqrt (by linarith)
  have he : (b-a)*(b+a)=1 := by nlinarith
  have hbsa : a*(b+a)≤2*b^2 := by
    have H := mul_le_mul hab (show b+a≤b+b by linarith) (show 0≤b+a by positivity) hb.le
    nlinarith
  change b/((j:ℝ)+1)^2≤2*(1/a-1/b)
  rw [←hbs,show b/(b^2)^2=1/(b^2*b) by field_simp]
  rw [show 1/a-1/b=1/(a*b*(b+a)) by field_simp; nlinarith]
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hbsa hb.le]

theorem finite_sqrt_offset_tail (H M : ℕ) (hH : 0<H) :
    (∑ t∈Finset.range M, Real.sqrt ((H:ℝ)+(t:ℝ)+1)/((H:ℝ)+(t:ℝ)+1)^2) ≤
      2*(1/Real.sqrt (H:ℝ)-1/Real.sqrt ((H:ℝ)+(M:ℝ))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have K := sqrt_tail_step (H+M) (by omega)
    push_cast at K ⊢
    rw [←add_assoc]
    linarith

#print axioms finite_sqrt_offset_tail
end ErdosMultiplicity
