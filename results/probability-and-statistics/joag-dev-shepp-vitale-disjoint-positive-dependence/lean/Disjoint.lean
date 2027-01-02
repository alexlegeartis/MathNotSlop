import Pairs
namespace Joag
open Finset
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem partitions : ∀ s : Finset (Fin 4),
    s=∅ ∨ s=univ ∨ (∃ i : Fin 4, s={i}) ∨ (∃ i : Fin 4, sᶜ={i}) ∨
      ∃ i j k l : Fin 4, Distinct i j k l ∧ s={i,j} ∧ sᶜ={k,l} := by decide +kernel
lemma empty_dep {f g : Ω → ℝ} (hd : Depends ∅ f) : C f g=0 := by
  have E : f = fun _ => f (fun _=>false) := funext (fun x => hd x _ (by simp))
  rw [E,C_const]
theorem complement_cov (s : Finset (Fin 4)) {f g : Ω→ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (df : Depends s f) (dg : Depends sᶜ g) : 0 ≤ C f g := by
  rcases partitions s with h|h|⟨i,h⟩|⟨i,h⟩|⟨i,j,k,l,hd,hs,ht⟩
  · rw [h] at df
    rw [empty_dep df]
  · have H : Depends ∅ g := by simpa [h] using dg
    rw [C_symm,empty_dep H]
  · rw [h] at df
    exact singleton_dep hf hg df
  · rw [h] at dg
    rw [C_symm]
    exact singleton_dep hg hf dg
  · rw [hs] at df
    rw [ht] at dg
    exact pair_pair hd hf hg df dg
/-- Stronger than DPLD: all increasing real functions of disjoint blocks. -/
theorem disjoint_cov (s t : Finset (Fin 4)) {f g : Ω→ℝ}
    (h : Disjoint s t) (hf : Monotone f) (hg : Monotone g)
    (df : Depends s f) (dg : Depends t g) : 0 ≤ C f g := by
  exact complement_cov s hf hg df (dg.mono (by intro i hi; simp; exact fun hm => Finset.disjoint_left.mp h hm hi))
end Joag
