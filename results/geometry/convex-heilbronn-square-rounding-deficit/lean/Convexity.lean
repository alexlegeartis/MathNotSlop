import Stability

namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem signed_height_positive (f : ℕ→ℝ) {n p m : ℕ}
    (hm0 : 0<m) (hmn : m<n) (hpn : p<n)
    (hf0 : 0<f 0) (hfn : f (n-1)<0)
    (hpp : ∀i<p,0≤f i) (hpm : ∀i≥p, f i≤0)
    (hclosed : ∑ i∈Finset.range n,f i=0) :
    0<∑ i∈Finset.range m,f i := by
  by_cases hmp : m≤p
  · exact Finset.sum_pos' (fun i hi=>hpp i ((Finset.mem_range.mp hi).trans_le hmp))
      ⟨0,Finset.mem_range.mpr hm0,hf0⟩
  · have H : (∑ i∈Finset.Ico m n,f i)<0 := by
      apply Finset.sum_neg'
      · intro i hi
        exact hpm i ((le_of_not_ge hmp).trans (Finset.mem_Ico.mp hi).1)
      · exact ⟨n-1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hfn⟩
    rw [Finset.sum_Ico_eq_sub _ hmn.le,hclosed,zero_sub,neg_neg_iff_pos] at H
    exact H

theorem signed_height_is_cross (u : ℝ × ℝ) (w : ℕ→ℝ × ℝ) (m : ℕ) :
    cross u ((∑ i∈Finset.range m,(w i).1),(∑ i∈Finset.range m,(w i).2)) =
      ∑ i∈Finset.range m,cross u (w i) := by
  simp [cross,Finset.sum_sub_distrib,Finset.mul_sum]

#print axioms signed_height_positive
#print axioms signed_height_is_cross
end OSP.HeilbronnRounding
