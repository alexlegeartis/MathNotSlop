import Gibbs
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace EPPF

theorem pair_formula (P : Law) (hs : Single P) (hp : PairsPos P) (h3 : TriplesPos P)
    (a b : ℕ) :
    P.p [a,b] = V P (a+b+2) 2 * (weights P a * weights P b) := by
  simpa [total, Nat.add_assoc] using Gibbs_formula P hs hp h3 [a,b]

theorem V_pair_pos (P : Law) (hs : Single P) (hp : PairsPos P) (h3 : TriplesPos P)
    (a b : ℕ) : 0 < V P (a+b+2) 2 := by
  have H := pair_formula P hs hp h3 a b
  have H1 := hp a b
  rw [H] at H1
  exact pos_of_mul_pos_left H1 (mul_nonneg (weights_pos P hp a).le (weights_pos P hp b).le)

theorem f_pair_eq (P : Law) (q : ℕ → ℕ → ℝ)
    (hq : ∀ l, P.p (l++[0]) = q (total l) l.length * P.p l)
    (hp : PairsPos P) (h3 : TriplesPos P) (a b : ℕ) :
    V P (a+b+3) 2 * (f P a + f P b) = (1-q (a+b+2) 2) * V P (a+b+2) 2 := by
  have hs : Single P := ⟨q,hq⟩
  have H := P.cons [a,b]
  rw [hq] at H
  simp only [joins,ext,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at H
  have T : total [a,b] = a+b+2 := by simp [total]
  rw [T] at H
  simp only [List.length_cons,List.length_nil] at H
  rw [pair_formula P hs hp h3 a b, pair_formula P hs hp h3 (a+1) b,
    pair_formula P hs hp h3 a (b+1),
    show a+1+b+2=a+b+3 by omega,show a+(b+1)+2=a+b+3 by omega] at H
  simp only [weights] at H
  have W : 0 < weights P a * weights P b :=
    mul_pos (weights_pos P hp _) (weights_pos P hp _)
  apply mul_right_cancel₀ W.ne'
  norm_num at H
  linear_combination -H

theorem f_affine (P : Law) (hs : Single P) (hp : PairsPos P) (h3 : TriplesPos P) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : ℕ, f P a = 1+a*c := by
  obtain ⟨q,hq⟩ := hs
  apply affine_positive (f P) (f_zero P hp) (f_pos P hp)
  intro a
  have H := f_pair_eq P q hq hp h3 (a+1) 0
  have J := f_pair_eq P q hq hp h3 a 1
  have H₁ : a+1+0+3 = a+1+3 := by omega
  have H₂ : a+1+0+2 = a+1+2 := by omega
  rw [H₁,H₂] at H
  have hV : V P (a+1+3) 2 ≠ 0 := by
    have := V_pair_pos P ⟨q,hq⟩ hp h3 (a+1) 1
    rw [show a+1+1+2 = a+1+3 by omega] at this
    exact this.ne'
  exact mul_left_cancel₀ hV (H.trans J.symm)

noncomputable def affineWeights (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | a+1 => (1+a*c)*affineWeights c a

theorem weights_affine (P : Law) (c : ℝ) (h : ∀ a, f P a = 1+a*c) (a : ℕ) :
    weights P a = affineWeights c a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [weights,affineWeights,h,ih]

theorem weights_flat (a : ℕ) : affineWeights 0 a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [affineWeights,ih]

noncomputable def rising (α : ℝ) (a : ℕ) : ℝ :=
  ∏ i ∈ Finset.range a, (1-α+(i:ℝ))

theorem weights_rising (c : ℝ) (hc : 0 < c) (a : ℕ) :
    affineWeights c a = c^a * rising (1-1/c) a := by
  induction a with
  | zero => simp [affineWeights,rising]
  | succ a ih =>
    rw [affineWeights,ih,pow_succ]
    unfold rising
    rw [Finset.prod_range_succ]
    field_simp
    <;> ring

theorem prod_rising (c : ℝ) (hc : 0 < c) (l : List ℕ) :
    (l.map (affineWeights c)).prod = c^l.sum * (l.map (rising (1-1/c))).prod := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [weights_rising c hc a, ih,pow_add]
    ring

def NormalizedGibbs (P : Law) : Prop :=
  ∃ V : ℕ → ℕ → ℝ, (∀ n k, 0 ≤ V n k) ∧
  ((∀ l, P.p l = V (total l) l.length) ∨
    ∃ α : ℝ, α < 1 ∧ ∀ l, P.p l = V (total l) l.length * (l.map (rising α)).prod)

theorem normalized_gibbs_of_three (P : Law) (hs : Single P) (hp : PairsPos P)
    (h3 : TriplesPos P) : NormalizedGibbs P := by
  obtain ⟨c,hc,h⟩ := f_affine P hs hp h3
  by_cases hz : c=0
  · subst c
    refine ⟨V P,V_nonneg P hp,Or.inl ?_⟩
    intro l
    rw [Gibbs_formula P hs hp h3 l]
    have H : ∀ a, weights P a = 1 := fun a => (weights_affine P 0 h a).trans (weights_flat a)
    rw [funext H,List.prod_map_one,mul_one]
  · have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm hz)
    refine ⟨fun n k => V P n k*c^(n-k),fun n k => mul_nonneg (V_nonneg P hp n k) (by positivity),
      Or.inr ⟨1-1/c,by have := one_div_pos.mpr hc'; linarith,?_⟩⟩
    intro l
    rw [Gibbs_formula P hs hp h3 l]
    rw [funext (weights_affine P c h),prod_rising c hc']
    dsimp only
    rw [show total l-l.length=l.sum by simp [total]]
    ring
end EPPF
