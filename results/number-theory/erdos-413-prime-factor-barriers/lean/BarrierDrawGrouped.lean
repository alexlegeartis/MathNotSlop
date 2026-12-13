import BarrierDrawFiber
import BarrierDrawScale
open scoped BigOperators
namespace OSP.Erdos413

theorem drawLabel_occupied {J P : Type*} [Fintype J] [Fintype P]
    {k : J → ℕ} (a : (Σ j, Fin (k j)) ↪ P) :
    occupied (drawLabel a) = Finset.univ.map a := by
  classical
  ext p
  simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  unfold drawLabel
  split
  next h => simpa using h
  next h => simpa using h

theorem draw_weight_product {J P : Type*} [Fintype J] [Fintype P]
    {k : J → ℕ} (a : (Σ j, Fin (k j)) ↪ P) (w : P → ℝ) :
    (∏ i, w (a i)) = ∏ p ∈ occupied (drawLabel a), w p := by
  classical
  rw [drawLabel_occupied, Finset.prod_map]

open scoped Classical in
theorem draw_grouped_weight {J P : Type*} [Fintype J] [Fintype P] [DecidableEq J]
    (k : J → ℕ) (w : P → ℝ) :
    (∑ a : (Σ j, Fin (k j)) → P, if Function.Injective a then ∏ i, w (a i) else 0) =
      (∏ j, ((k j).factorial : ℝ)) *
        ∑ t ∈ templates k, ∏ p ∈ occupied t, w p := by
  classical
  let T := {t : P → Option J // exactCounts t k}
  let E := (Σ j, Fin (k j)) ↪ P
  let f (a : E) : T := ⟨drawLabel a, drawLabel_exactCounts a⟩
  let W (a : E) : ℝ := ∏ i, w (a i)
  have he : (∑ a : (Σ j, Fin (k j)) → P, if Function.Injective a then ∏ i, w (a i) else 0) =
      ∑ a : E, W a := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun a ha => (⟨a,(Finset.mem_filter.mp ha).2⟩ : E))
      (fun a ha => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb H
      exact congrArg Function.Embedding.toFun H
    · intro a _
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.injective⟩, ?_⟩
      exact Function.Embedding.ext fun _ => rfl
    · intro a ha
      rfl
  rw [he]
  have hf (t : T) : Fintype.card {a : E // f a = t} = ∏ j, (k j).factorial := by
    let A : {a : E // f a = t} ≃ {a : E // drawLabel a = t.val} :=
      Equiv.subtypeEquivRight (fun a => Subtype.ext_iff)
    exact (Fintype.card_congr A).trans (drawLabelFiber_card _ t.property)
  have ht (t : T) : (∑ a : {a : E // f a = t}, W a.val) =
      (∏ j, ((k j).factorial : ℝ)) * ∏ p ∈ occupied t.val, w p := by
    have H (a : {a : E // f a = t}) : W a.val = ∏ p ∈ occupied t.val, w p := by
      exact (draw_weight_product a.val w).trans (congrArg
        (fun s => ∏ p ∈ occupied s,w p) (congrArg Subtype.val a.property))
    simp_rw [H]
    simp [hf, Nat.cast_prod]
  calc
    _ = ∑ t : T, ∑ a : {a : E // f a = t}, W a.val := by
      rw [← Fintype.sum_sigma (fun x : Σ t : T, {a : E // f a = t} => W x.2.val)]
      exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv f).symm _ _ (fun a => rfl)
    _ = ∑ t : T, (∏ j, ((k j).factorial : ℝ)) * ∏ p ∈ occupied t.val, w p :=
      Finset.sum_congr rfl fun t _ => ht t
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      -- Change the subtype sum into the exact-filter sum over all templates.
      exact (Finset.sum_subtype (p := fun t : P → Option J => exactCounts t k)
        (templates (P := P) k) (fun t => by simp only [templates, Finset.mem_filter, Finset.mem_univ, true_and])
        (fun t : P → Option J => ∏ p ∈ occupied t, w p)).symm

#print axioms draw_grouped_weight
end OSP.Erdos413
