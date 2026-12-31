import Minimal
open scoped ENNReal BigOperators
open Set MeasureTheory Function
namespace CoverHart
noncomputable section

theorem metric_finiteCH {X : Type*} [Fintype X] {L : Loss X} (h : MetricLoss L) : FiniteCH L := by
  apply copositive_iff.2
  refine ⟨h.1,h.2.1,fun a p hp=>?_⟩
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  have H := h.2.2.2.1 i a j
  rw [h.2.2.1 i a] at H
  exact mul_nonneg (mul_nonneg (hp i) (hp j)) (sub_nonneg.mpr H)

theorem negDef_finiteCH {X : Type*} [Fintype X] {L : Loss X} (h : NegDef L) : FiniteCH L := by
  refine ⟨h.1,h.2.1,fun p hp a=>?_⟩
  let z : Option X→X := fun i=>i.getD a
  let c : Option X→ℝ := fun i=>i.elim (-1) p
  have hc : ∑i,c i=0 := by
    rw [Fintype.sum_option]
    simp [c,hp.2]
  have H := h.2.2.2 (Option X) z c hc
  simp_rw [Fintype.sum_option] at H
  simp only [c,z,Option.elim_none,Option.elim_some,Option.getD_none,Option.getD_some,
    h.2.1 a,zero_mul,add_zero,zero_add,mul_neg_one,neg_one_mul,mul_add,Finset.sum_add_distrib] at H
  simp only [neg_zero,zero_add] at H
  change -(mean L p a) + ((∑i,p i * (-L i a)) + quad L p)≤0 at H
  have hsym : (∑i,p i*(-L i a))= -(mean L p a) := by
    rw [mean,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi; rw [h.2.2.1 i a]; ring
  rw [hsym] at H
  linarith

theorem generator_finiteCH {X : Type*} [Fintype X] [TopologicalSpace X] [MeasurableSpace X]
    {L : Loss X} (h : Generator L) : FiniteCH L := by
  rcases h with h|h
  · exact metric_finiteCH h.1
  · exact negDef_finiteCH h.1

theorem mean_combo {X : Type*} [Fintype X] {n : ℕ} (L : Loss X) (G : Fin n→Loss X) (c : Fin n→ℝ)
    (hL : ∀a b,L a b=∑i,c i*G i a b) (p : X→ℝ) (a : X) :
    mean L p a=∑i,c i*mean (G i) p a := by
  simp only [mean,hL,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj; ring

theorem quad_combo {X : Type*} [Fintype X] {n : ℕ} (L : Loss X) (G : Fin n→Loss X) (c : Fin n→ℝ)
    (hL : ∀a b,L a b=∑i,c i*G i a b) (p : X→ℝ) :
    quad L p=∑i,c i*quad (G i) p := by
  simp only [quad,mean_combo L G c hL p,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj; ring

theorem cone_finiteCH {X : Type*} [Fintype X] [TopologicalSpace X] [MeasurableSpace X]
    {L : Loss X} (h : GeneratedCone L) : FiniteCH L := by
  obtain ⟨n,G,c,hc,hG,hL⟩:=h
  have hg (i : Fin n) := generator_finiteCH (hG i)
  refine ⟨?_,fun a=>?_,fun p hp a=>?_⟩
  · intro a b; rw [hL]; exact Finset.sum_nonneg fun i _=>mul_nonneg (hc i) ((hg i).1 a b)
  · rw [hL]
    simp only [fun i=>(hg i).2.1 a,mul_zero,Finset.sum_const_zero]
  · rw [quad_combo L G c hL p,mean_combo L G c hL p a,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have H := mul_le_mul_of_nonneg_left ((hg i).2.2 p hp a) (hc i)
    nlinarith only [H]

/-- On every actual finite Hausdorff Borel space the two families really
generate only losses in the Cover–Hart class. Together with the exhibited
four-point witness this gives strict inclusion (not just inequality of sets). -/
theorem cone_subset_actual_finite {X : Type*} [Fintype X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {L : Loss X} (h : GeneratedCone L) : CoverHartClass L :=
  actual_of_finiteCH (cone_finiteCH h)
end
end CoverHart
