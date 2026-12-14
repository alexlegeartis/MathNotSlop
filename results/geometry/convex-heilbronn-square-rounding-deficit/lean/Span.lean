import Stability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem subset_abs_half {ι : Type*} [Fintype ι] (s : Finset ι) (f : ι→ℝ)
    (h : ∑ i,f i=0) :
    |∑ i∈s,f i|≤(∑ i,|f i|)/2 := by
  classical
  have H := Finset.sum_compl_add_sum s f
  have H' := Finset.sum_compl_add_sum s (fun i=>|f i|)
  rw [h] at H
  have E : ∑ i∈sᶜ,f i=-(∑ i∈s,f i) := by linarith only [H]
  have P := Finset.abs_sum_le_sum_abs f s
  have Q := Finset.abs_sum_le_sum_abs f sᶜ
  rw [E,abs_neg] at Q
  linarith only [P,Q,H']

def gridVertex (n : ℕ) (e : Fin n→ℝ × ℝ) (i : Fin n) : ℝ × ℝ :=
  ((∑ j∈(Finset.univ.filter (fun j : Fin n => j < i)), (e j).1),
   (∑ j∈(Finset.univ.filter (fun j : Fin n => j < i)), (e j).2))

theorem prefix_diff_abs_half {n : ℕ} (f : Fin n→ℝ) (h : ∑ i,f i=0) (i j : Fin n) :
    |(∑ k∈(Finset.univ.filter (fun k : Fin n => k < j)), f k) -
      (∑ k∈(Finset.univ.filter (fun k : Fin n => k < i)), f k)| ≤ (∑ i,|f i|)/2 := by
  classical
  suffices H : ∀ i j : Fin n, i≤j →
      |(∑ k∈(Finset.univ.filter (fun k : Fin n => k < j)), f k) -
       (∑ k∈(Finset.univ.filter (fun k : Fin n => k < i)), f k)| ≤ (∑ i,|f i|)/2 by
    rcases le_total i j with hj|hj
    · exact H i j hj
    · rw [abs_sub_comm]; exact H j i hj
  intro i j hij
  let X := Finset.univ.filter (fun k : Fin n => k < i)
  let Y := Finset.univ.filter (fun k : Fin n => k < j)
  have Hxy : X⊆Y := fun k hk=>Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans_le hij⟩
  have H := Finset.sum_sdiff Hxy (f := f)
  change |(∑ k∈Y,f k)-(∑ k∈X,f k)|≤_
  rw [← eq_sub_iff_add_eq.mpr H]
  exact subset_abs_half (Y\X) f h

theorem translate_into_square {n : ℕ} [NeZero n] (e : Fin n→ℝ × ℝ) (B : ℝ)
    (hB : 0<B)
    (hx : ∑ i,(e i).1=0) (hy : ∑ i,(e i).2=0)
    (sx : (∑ i,|(e i).1|)≤2*B) (sy : (∑ i,|(e i).2|)≤2*B) :
    ∃ a b : ℝ, ∀ i, (gridVertex n e i).1/B+a∈Set.Icc (0:ℝ) 1 ∧
      (gridVertex n e i).2/B+b∈Set.Icc (0:ℝ) 1 := by
  classical
  let x : Fin n→ℝ := fun i=>(gridVertex n e i).1
  let y : Fin n→ℝ := fun i=>(gridVertex n e i).2
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  refine ⟨-x i/B,-y j/B,fun k => ?_⟩
  have dx := (abs_le.mp (prefix_diff_abs_half (fun j => (e j).1) hx i k)).2
  have dy := (abs_le.mp (prefix_diff_abs_half (fun j => (e j).2) hy j k)).2
  have HI := hi k (Finset.mem_univ _)
  have HJ := hj k (Finset.mem_univ _)
  change x k/B + -x i/B ∈ Set.Icc (0:ℝ) 1 ∧ y k/B + -y j/B ∈ Set.Icc (0:ℝ) 1
  rw [neg_div,neg_div,← sub_eq_add_neg, ← sub_eq_add_neg,← sub_div,← sub_div]
  exact ⟨⟨div_nonneg (sub_nonneg.mpr HI) hB.le,(div_le_iff₀ hB).2 (by
      change x k-x i≤(∑ i,|(e i).1|)/2 at dx
      linarith only [dx,sx])⟩,
    ⟨div_nonneg (sub_nonneg.mpr HJ) hB.le,(div_le_iff₀ hB).2 (by
      change y k-y j≤(∑ i,|(e i).2|)/2 at dy
      linarith only [dy,sy])⟩⟩

#print axioms prefix_diff_abs_half
#print axioms translate_into_square
end OSP.HeilbronnRounding
