import Jacobi
import Mathlib.Algebra.Polynomial.BigOperators
open MeasureTheory Set Filter Polynomial Finset
namespace JacobiQuad
noncomputable section
open Classical

def cardinal (s : Finset ℝ) (v : ℝ) : ℝ[X] :=
  C (((cardP s v).eval v)⁻¹)*cardP s v

lemma cardinal_delta {s : Finset ℝ} {v x : ℝ} (hx : x∈s) :
    (cardinal s v).eval x = if v=x then 1 else 0 := by
  unfold cardinal
  rw [eval_mul,eval_C]
  split_ifs with h
  · subst x
    exact inv_mul_cancel₀ (cardP_at_ne _ _)
  · rw [cardP_at_other hx (Ne.symm h),mul_zero]

lemma cardinal_deg {s : Finset ℝ} {v : ℝ} (hv : v∈s) :
    (cardinal s v).natDegree < s.card := by
  unfold cardinal
  have H := natDegree_C_mul_le (((cardP s v).eval v)⁻¹) (cardP s v)
  rw [cardP_deg hv] at H
  have hc := Finset.card_pos.mpr ⟨v,hv⟩
  omega

lemma eq_of_eval_on {s : Finset ℝ} {F H : ℝ[X]} (hF : F.natDegree<s.card)
    (hH : H.natDegree<s.card) (he : ∀ x∈s, F.eval x=H.eval x) : F=H := by
  by_contra hn
  have h : F-H≠0 := sub_ne_zero.mpr hn
  have hd : (F-H).natDegree<s.card := (natDegree_sub_le F H).trans_lt (max_lt hF hH)
  have hs : s.val ⊆ (F-H).roots := by
    intro x hx
    apply (Polynomial.mem_roots h).mpr
    unfold Polynomial.IsRoot
    rw [eval_sub,he x hx,sub_self]
  exact (not_le_of_gt hd) (Polynomial.card_le_degree_of_subset_roots hs)

lemma lagrange_expand {s : Finset ℝ} {F : ℝ[X]} (hd : F.natDegree<s.card) :
    F=∑ v∈s,C (F.eval v)*cardinal s v := by
  have hs : 0<s.card := by omega
  apply eq_of_eval_on hd
  · have H := natDegree_sum_le_of_forall_le (s:=s)
      (fun v=>C (F.eval v)*cardinal s v) (n:=s.card-1)
      (fun v hv=> (natDegree_C_mul_le _ _).trans (by have := cardinal_deg hv; omega))
    omega
  · intro x hx
    rw [eval_finsetSum]
    simp only [eval_mul,eval_C,cardinal_delta hx]
    rw [Finset.sum_eq_single x]
    · simp
    · intro v hv hne
      simp [hne]
    · exact fun h => (h hx).elim

/-- Since cardinal polynomials span all polynomials of degree below the node count,
their integrals are the unique coefficients of the interpolatory rule. -/
theorem interp_exact {μ : Measure ℝ} (D : IntervalMeasure μ) {s : Finset ℝ}
    {F : ℝ[X]} (hd : F.natDegree<s.card) :
    (∫ x,F.eval x ∂μ)=∑ v∈s,(∫ x,(cardinal s v).eval x ∂μ)*F.eval v := by
  have H := lagrange_expand hd
  conv_lhs => rw [H]
  simp only [eval_finsetSum,eval_mul,eval_C]
  rw [integral_finsetSum _ (fun v _=> (poly_integrable D (cardinal s v)).const_mul (F.eval v))]
  apply Finset.sum_congr rfl
  intro v hv
  rw [integral_const_mul,mul_comm]

lemma interp_unique {μ : Measure ℝ} {s : Finset ℝ} {w : ℝ→ℝ}
    (hex : ∀ F : ℝ[X], F.natDegree<s.card →
      (∫ x,F.eval x ∂μ)=∑ v∈s,w v * F.eval v) {v : ℝ} (hv : v∈s) :
    w v=∫ x,(cardinal s v).eval x ∂μ := by
  rw [hex _ (cardinal_deg hv),Finset.sum_eq_single v]
  · simp [cardinal_delta hv]
  · intro r hr hn
    simp [cardinal_delta hr,Ne.symm hn]
  · exact fun h=>(h hv).elim

lemma integral_cardinal {μ : Measure ℝ} (s : Finset ℝ) (v : ℝ) :
    (∫ x,(cardinal s v).eval x ∂μ)=(∫ x,(cardP s v).eval x ∂μ)/(cardP s v).eval v := by
  unfold cardinal
  simp only [eval_mul,eval_C,integral_const_mul]
  rw [div_eq_mul_inv,mul_comm]

end
end JacobiQuad
