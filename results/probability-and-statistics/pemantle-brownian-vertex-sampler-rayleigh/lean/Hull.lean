import Cone
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic
namespace BrownVertex
open Finset
noncomputable section
def vertex4 (S : Finset (Fin 4)) : Fin 4 → ℝ := fun i => if i∈S then 1 else 0
abbrev verts := vertex4 '' ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))) : Set _)
lemma convexHyp : Convex ℝ {z | hyp z} := by
  intro x hx y hy a b ha hb hab
  change hyp x at hx
  change hyp y at hy
  constructor
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1),
      by nlinarith [mul_le_mul_of_nonneg_left (hx.1 i).2 ha,mul_le_mul_of_nonneg_left (hy.1 i).2 hb]⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hx.2,hy.2]
    linarith
lemma vmem : verts ⊆ {z | hyp z} := by
  rintro _ ⟨S,hs,rfl⟩
  have hc : S.card=2 := (Finset.mem_powersetCard.mp hs).2
  constructor
  · intro i; unfold vertex4; split <;> norm_num
  · unfold vertex4
    rw [← Finset.sum_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp]
    simp [hc]
def edges : Fin 6 → Finset (Fin 4) := ![{0,1},{0,2},{0,3},{2,3},{1,3},{1,2}]
lemma edge_ok : ∀ j, edges j ∈ (univ.powersetCard 2 : Finset (Finset (Fin 4))) := by decide
set_option maxHeartbeats 1500000 in
theorem hyp_hull (z : Fin 4 → ℝ) : hyp z ↔ z ∈ convexHull ℝ verts := by
  refine ⟨fun hz => ?_,fun h => convexHull_min vmem convexHyp h⟩
  have s := hz.2
  simp [Fin.sum_univ_succ] at s
  obtain ⟨a0,a1⟩ := hz.1 0
  obtain ⟨b0,b1⟩ := hz.1 1
  obtain ⟨c0,c1⟩ := hz.1 2
  obtain ⟨d0,d1⟩ := hz.1 3
  let p := max 0 (z 0+z 1-1)
  let q := max 0 (z 0+z 2-1)
  let r := z 0-p-q
  let w : Fin 6 → ℝ := ![p,q,r,p+1-z 0-z 1,q+1-z 0-z 2,r+1-z 0-z 3]
  have ep : p=0 ∨ p=z 0+z 1-1 := by
    unfold p; rcases le_total 0 (z 0+z 1-1) with h|h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  have eq : q=0 ∨ q=z 0+z 2-1 := by
    unfold q; rcases le_total 0 (z 0+z 2-1) with h|h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  have pp : 0 ≤ p := le_max_left _ _
  have qq : 0 ≤ q := le_max_left _ _
  have hp : z 0+z 1-1 ≤ p := le_max_right _ _
  have hq : z 0+z 2-1 ≤ q := le_max_right _ _
  have pos : ∀ j ∈ univ, 0 ≤ w j := by
    intro j _
    fin_cases j
    · exact pp
    · exact qq
    · change 0 ≤ z 0-p-q
      rcases ep with ep|ep <;> rcases eq with eq|eq <;> linarith
    · change 0 ≤ p+1-z 0-z 1
      linarith
    · change 0 ≤ q+1-z 0-z 2
      linarith
    · change 0 ≤ (z 0-p-q)+1-z 0-z 3
      rcases ep with ep|ep <;> rcases eq with eq|eq <;> linarith

  have tot : ∑ i, w i = 1 := by
    simp [Fin.sum_univ_succ,w,r]
    <;> linarith
  have mem : ∀ j ∈ univ, vertex4 (edges j) ∈ convexHull ℝ verts :=
    fun j _ => subset_convexHull ℝ verts ⟨edges j,edge_ok j,rfl⟩
  have veq : ∑ j, w j • vertex4 (edges j) = z := by
    funext i
    rw [Finset.sum_apply]
    fin_cases i
    · norm_num [Fin.sum_univ_succ,w,edges,vertex4,r,Fin.ext_iff] <;> linarith
    · norm_num [Fin.sum_univ_succ,w,edges,vertex4,r,Fin.ext_iff] <;> linarith
    · norm_num [Fin.sum_univ_succ,w,edges,vertex4,r,Fin.ext_iff]
      change q + (p+1-z 0-z 1+(z 0-p-q+1-z 0-z 3)) = z 2
      linarith
    · norm_num [Fin.sum_univ_succ,w,edges,vertex4,r,Fin.ext_iff]
      change z 0-p-q+(p+1-z 0-z 1+(q+1-z 0-z 2)) = z 3
      linarith

  have H := (convex_convexHull ℝ verts).sum_mem pos tot mem
  rwa [veq] at H
end
end BrownVertex
