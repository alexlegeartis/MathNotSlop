import BarrierActualModel
import BarrierLowerAssembly
import BarrierTemplateError
import BarrierResidueAdapter
open scoped BigOperators
namespace OSP.Erdos413

theorem subtype_symmetric_mass (P : Finset ℕ) (Q : Finset {p // p∈P}) (r : ℕ) (w : ℕ → ℝ) :
    (∑ s ∈ Q.powersetCard r, ∏ p ∈ s, w p.val) =
    ∑ s ∈ (Q.map (Function.Embedding.subtype (·∈P))).powersetCard r, ∏ p ∈ s, w p := by
  rw [Finset.powersetCard_map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro s hs
  rw [show (Finset.mapEmbedding (Function.Embedding.subtype (·∈P))).toEmbedding s =
      s.map (Function.Embedding.subtype (·∈P)) from rfl,Finset.prod_map]
  rfl

theorem window_subtype_normalization (ε C : ℝ) (x : ℕ) (hm : 2≤numberLabels ε (scaleL x)) :
    let P := primeWindow ε C x
    let m := numberLabels ε (scaleL x)
    let W (p : {p // p∈P}) := ((1:ℝ)/(p.val:ℝ))/(1-(m:ℝ)/(p.val:ℝ))
    let S := ∑ p,W p
    let K := ∑ j : Fin m,labelCount ε j.val
    (∏ p : {p // p∈P},(1-(m:ℝ)/(p.val:ℝ))) *
      (S^K*(1-(K:ℝ)^2*((∑ p,W p^2)/S^2)) /
        ∏ j : Fin m, ((labelCount ε j.val).factorial:ℝ)) = lowerIndependentWeight ε C x := by
  classical
  dsimp only
  let P := primeWindow ε C x
  let m := numberLabels ε (scaleL x)
  have Hm : m≤m^4 := by
    calc
      _ ≤ m*m := by nlinarith
      _ = m^2 := by ring
      _ ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp (p : ℕ) (h:p∈P) : m<p := Hm.trans_lt (primeWindow_mem_lower h)
  have hW (p : ℕ) (h:p∈P) :
      ((1:ℝ)/(p:ℝ))/(1-(m:ℝ)/(p:ℝ)) = 1/((p:ℝ)-m) := by
    have H : (m:ℝ)<(p:ℝ) := by exact_mod_cast hp p h
    have H0 : (0:ℝ)<p := (Nat.cast_nonneg (α:=ℝ) m).trans_lt H
    have H1 : 0<1-(m:ℝ)/(p:ℝ) := by
      rw [sub_pos,div_lt_iff₀ H0,one_mul]; exact H
    field_simp [H0.ne', H1.ne', (sub_pos.mpr H).ne']
    <;> ring
  change (∏ p : {p // p∈P},(1-(m:ℝ)/(p.val:ℝ))) * _ = _
  rw [← Finset.prod_subtype P (by simp) (fun p : ℕ => 1-(m:ℝ)/(p:ℝ))]
  have e1 : (∑ p : {p // p∈P}, ((1:ℝ)/(p.val:ℝ))/(1-(m:ℝ)/(p.val:ℝ))) =
      shiftedWindowMass ε C x := by
    rw [shiftedWindowMass, ← Finset.sum_subtype P (by simp) (fun p : ℕ => ((1:ℝ)/(p:ℝ))/(1-(m:ℝ)/(p:ℝ)))]
    exact Finset.sum_congr rfl fun p hp => hW p hp
  have e2 : (∑ p : {p // p∈P}, (((1:ℝ)/(p.val:ℝ))/(1-(m:ℝ)/(p.val:ℝ)))^2) =
      ∑ p ∈ P, (1:ℝ)/((p:ℝ)-m)^2 := by
    rw [← Finset.sum_subtype P (by simp) (fun p : ℕ => (((1:ℝ)/(p:ℝ))/(1-(m:ℝ)/(p:ℝ)))^2)]
    apply Finset.sum_congr rfl
    intro p hp'
    rw [hW p hp',div_pow,one_pow]
  rw [e1,e2]
  rw [Fin.sum_univ_eq_sum_range,Fin.prod_univ_eq_prod_range (fun j : ℕ => ((labelCount ε j).factorial:ℝ))]
  unfold lowerIndependentWeight collisionDefect windowVacancy totalLabels
  change _ = (∏ p ∈ P, (1-(m:ℝ)/(p:ℝ))) * _ * _
  ring

#print axioms subtype_symmetric_mass
#print axioms window_subtype_normalization
end OSP.Erdos413
