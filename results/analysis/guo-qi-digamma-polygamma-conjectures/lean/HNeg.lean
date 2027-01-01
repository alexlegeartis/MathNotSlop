import HSeries
import Short
open Set Filter Topology
namespace GuoQi
noncomputable section
set_option backward.isDefEq.respectTransparency false

lemma nonneg_axis_term {n x : ℝ} (hn : 1≤n) (hx : 0≤x) (hx1 : x<1) : hTerm n x < 0 := by
  have hn0 : 0<n := by linarith
  have ha : 0<n+x := by positivity
  have hb : 0<n+x^2 := by positivity
  have hC : 0 < 6*x*n^3+(3*x^3+9*x^2+3*x+3)*n^2+x^3*((x-5/2)^2+27/4)*n+9*x^2*n+2*x^4*(5-x-x^2) := by
    have H : 0 ≤ 5-x-x^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1.le)]
    positivity
  have hE : (n^2-2*n*x-3)*(n+x^2)^3+(3*x^2-n)*(n+x)^4 =
       (x-1)*n*(6*x*n^3+(3*x^3+9*x^2+3*x+3)*n^2+x^3*((x-5/2)^2+27/4)*n+9*x^2*n+2*x^4*(5-x-x^2)) := by ring
  unfold hTerm
  have E : (n^2-2*n*x-3)/(n+x)^4+(3*x^2-n)/(n+x^2)^3 = ((n^2-2*n*x-3)*(n+x^2)^3+(3*x^2-n)*(n+x)^4)/((n+x)^4*(n+x^2)^3) := by field_simp [ha.ne',hb.ne'] <;> ring
  rw [E,hE]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hx1) hn0) hC) (by positivity)

lemma first_neg {s : ℝ} (hs : 0<s) (hu : s<1) : (1-s)^3 * NegCert.term 1 s ≤ -7/4 := by
  have ht : 0<1-s := by linarith
  have hB : (3*s^2-1)/(1+s^2)^3 ≤ 1/4 := by
    apply (div_le_div_iff₀ (by positivity) (show (0:ℝ)<4 by norm_num)).2
    nlinarith only [show 0 ≤ (1-s^2)^2*(5+s^2) by positivity]
  have he : (1-s)^3*((1:ℝ)^2+2*1*s-3)/(1-s)^4 = -2 := by field_simp [ht.ne']; ring
  have hPow : (1-s)^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ ht.le (show 1-s≤1 by linarith) 3
  unfold NegCert.term
  simp only [one_pow,one_mul]
  rw [mul_add,mul_div_assoc']
  simp only [one_pow] at he
  rw [he]
  calc
    _ ≤ -2+(1-s)^3*(1/4) := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hB (show 0≤(1-s)^3 by positivity))
    _ ≤ -7/4 := by linarith

lemma telescoping (n : ℕ) : ∑ i ∈ Finset.range n, ((1:ℝ)/((i:ℝ)+1) - 1/((i:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

lemma cube_tail : (∑' i : ℕ, (((i:ℝ)+2)^3)⁻¹) ≤ 1/4 := by
  apply Real.tsum_le_of_sum_range_le (fun i => by positivity)
  intro N
  calc
    _ ≤ ∑ i ∈ Finset.range N, (1/4:ℝ)*(1/((i:ℝ)+1)-1/((i:ℝ)+2)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h1 : 0<(i:ℝ)+1 := by positivity
      have h2 : 0<(i:ℝ)+2 := by positivity
      field_simp [h1.ne',h2.ne']
      nlinarith [sq_nonneg (i:ℝ)]
    _ = (1/4:ℝ)*(1-1/((N:ℝ)+1)) := by rw [← Finset.mul_sum,telescoping]
    _ ≤ 1/4 := by
      have H : 0 < (1:ℝ)/((N:ℝ)+1) := by positivity
      linarith

lemma h2_neg_part {x : ℝ} (hl : -1<x) (hx : x<0) : h2 x < 0 := by
  let s := -x
  have hs : 0<s := by dsimp [s]; linarith
  have hu : s<1 := by dsimp [s]; linarith
  have hs3 : 0<(1-s)^3 := by positivity
  have eq (n : ℕ) : hTermNat x n = NegCert.term ((n:ℝ)+1) s := by unfold hTermNat hTerm NegCert.term s; ring_nf
  have A := (hTerm_sum hl).mul_left ((1-s)^3)
  have E := (summable_nat_add_iff 1).2 A
  have B : Summable (fun n : ℕ => 3*(((n:ℝ)+2)^3)⁻¹) := by
    have H := (summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.mpr (by decide : 1<3))
    simpa using H.mul_left (3:ℝ)
  have tail : (∑' n : ℕ, (1-s)^3*hTermNat x (n+1)) ≤ 3*(1/4) := by
    calc
      _ ≤ ∑' n : ℕ, 3*(((n:ℝ)+2)^3)⁻¹ := by
        apply E.tsum_le_tsum _ B
        intro n
        rw [eq]; push_cast
        have tt := NegCert.tail ((n:ℝ)+2) s (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hs hu
        simpa [add_assoc,div_eq_mul_inv,show (1:ℝ)+1=2 by norm_num] using tt
      _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left cube_tail (by norm_num)
  have first : (1-s)^3*hTermNat x 0 ≤ -7/4 := by rw [eq]; simpa using first_neg hs hu
  have rall : (1-s)^3*(∑' n : ℕ, hTermNat x n) < 0 := by
    rw [← tsum_mul_left,A.tsum_eq_zero_add]
    linarith
  rw [h2_sum hl]
  apply mul_neg_of_pos_of_neg (by norm_num)
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg hs3.le hn)) rall

lemma h2_neg_nonneg {x : ℝ} (hx : 0≤x) (hu : x<1) : h2 x < 0 := by
  have hl : -1<x := by linarith
  rw [h2_sum hl]
  apply mul_neg_of_pos_of_neg (by norm_num)
  have A := hTerm_sum hl
  have hn (n : ℕ) : hTermNat x n < 0 := nonneg_axis_term (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hx hu
  simpa only [tsum_zero] using A.tsum_lt_tsum (fun n => (hn n).le) (hn 0) summable_zero

lemma h2_neg {x : ℝ} (hl : -1<x) (hu : x<1) : h2 x < 0 := by
  rcases le_or_gt 0 x with hx|hx
  · exact h2_neg_nonneg hx hu
  · exact h2_neg_part hl hx

lemma h2_one : h2 1 = 0 := by simp [h2]
end
end GuoQi
