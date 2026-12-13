import BarrierUpperCRT
import BarrierLabels
import BarrierResidueAdapter
import BarrierCRTCount
open scoped BigOperators
namespace OSP.Erdos413

open scoped Classical in
theorem finite_window_product {m : ℕ} (P : Finset ℕ) (n : ℕ) (z : Fin m → ℝ) :
    (∏ j : Fin m, z j ^ (P.filter (fun p => residueLabel m (n%p)=some j)).card) =
      ∏ p ∈ P, (residueLabel m (n%p)).elim 1 z := by
  classical
  let lab (p : ℕ) := residueLabel m (n%p)
  let w (a : Option (Fin m)) := a.elim 1 z
  have H := fiber_weight P (Finset.univ : Finset (Option (Fin m))) lab w
    (fun p hp => Finset.mem_univ _)
  rw [univ_option, Finset.prod_insertNone] at H
  simpa [w,lab] using H.symm

open scoped Classical in
theorem finite_window_count_upper (P : Finset ℕ) {m : ℕ} (N r : ℕ)
    (hp : ∀ p∈P,p.Prime) (hm : ∀ p∈P,m<p) (z : Fin m → ℝ) (b : Fin m → ℕ)
    (h0 : ∀ j, 0<z j) (h1 : ∀ j, z j≤1) :
    let V (n : ℕ) (j : Fin m) :=
      (P.filter (fun p => residueLabel m (n%p)=some j)).card
    let f (a : ℕ) : ℝ := 1-(residueLabel m a).elim 1 z
    let v (p : ℕ) := (∑ j ∈ Finset.range p,f j)/(p:ℝ)
    let err := ∑ t ∈ P.powerset, if t.card ≤ 2*r then
      ∏ i ∈ t, ∑ j ∈ Finset.range i, |f j| else 0
    ((Finset.range N).filter (fun n => ∀ j : Fin m,V n j≤b j)).card ≤
    (N*((∏ p ∈ P,(1-v p))+(∑ t ∈ P.powersetCard (2*r+1),∏ p ∈ t,v p))+err) /
      ∏ j : Fin m,z j^b j := by
  classical
  dsimp only
  have hc : Set.Pairwise (P:Set ℕ) (fun i j => i.Coprime j) := by
    intro i hi j hj hn
    exact (Nat.coprime_primes (hp i hi) (hp j hj)).mpr hn
  have hf (i : ℕ) : (1-(residueLabel m i).elim 1 z) ∈ Set.Icc (0:ℝ) 1 := by
    cases h : residueLabel m i with
    | none => simp [h]
    | some j =>
      simp only [h, Option.elim_some, Set.mem_Icc]
      exact ⟨sub_nonneg.mpr (h1 j),sub_le_self _ (h0 j).le⟩
  have hw (n : ℕ) :
      (∏ j : Fin m, z j ^ (P.filter (fun p => residueLabel m (n%p)=some j)).card) =
      ∏ p ∈ P, (1-(1-(residueLabel m (n%p)).elim 1 z)) := by
    simpa only [sub_sub_cancel] using finite_window_product P n z
  have H := finite_upper_coprime_labels Finset.univ P id
    (fun p h => (hp p h).ne_zero) hc (fun _ a => 1-(residueLabel m a).elim 1 z)
    N r (fun n j => (P.filter (fun p => residueLabel m (n%p)=some j)).card)
    z b (fun j _ => h0 j) (fun j _ => h1 j) (fun i hi j hj => hf j) (fun n hn => hw n)
  simpa only [Finset.mem_univ, true_implies, id_eq] using H

#print axioms finite_window_count_upper
end OSP.Erdos413
