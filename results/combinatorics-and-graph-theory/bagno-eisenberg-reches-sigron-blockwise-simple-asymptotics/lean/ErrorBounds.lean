import Events
import BlockTail
import Ratio
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Blockwise
open Finset
noncomputable section
def normCount (n : ℕ) (S : Finset (Perm n)) : ℝ := S.card / (n.factorial:ℝ)
lemma normCount_mono {n : ℕ} {S T : Finset (Perm n)} (h : S⊆T) :
    normCount n S≤normCount n T := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)
lemma normCount_biUnion {n : ℕ} {ι : Type*} (T : Finset ι) (f : ι→Finset (Perm n)) :
    normCount n (T.biUnion f)≤∑ i∈T,normCount n (f i) := by
  classical
  unfold normCount
  simp only [div_eq_mul_inv,←Finset.sum_mul,←Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)
lemma norm_single (n j : ℕ) (hj : j≤n) :
    normCount n (events n (fun _ : Unit=>j)) ≤ BlockTail.term n j := by
  have H := single_card n j hj
  have C : (0:ℝ)<n.choose j := by exact_mod_cast Nat.choose_pos hj
  have J : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
  have N : (0:ℝ)<(n-j).factorial := by exact_mod_cast Nat.factorial_pos (n-j)
  have E : (n.factorial:ℝ) = (n.choose j:ℝ)*(j.factorial:ℝ)*((n-j).factorial:ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm
  calc
    _ ≤ ((n-j+1:ℕ):ℝ)^2*((j.factorial:ℝ)*((n-j).factorial:ℝ))/(n.factorial:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)
    _ = BlockTail.term n j := by unfold BlockTail.term; rw [E]; field_simp [C.ne',J.ne',N.ne'] <;> ring
lemma middle_bound (n : ℕ) (hn : 24≤n) :
    normCount n (middleSet n) ≤ 12000000 / (n:ℝ)^5 := by
  apply (normCount_biUnion _ _).trans
  refine (sum_le_sum (fun j hj=>norm_single n j (by have := (mem_Icc.mp hj).2; omega))).trans ?_
  exact BlockTail.tail n (by omega)

lemma norm_pair (n l m : ℕ) (hn : 24≤n) (hl : 4≤l) (hl' : l≤6)
    (hm : 4≤m) (hm' : m≤6) (h : 9≤l+m) :
    normCount n (events n (pairLen l m)) ≤ 265420800 / (n:ℝ)^5 := by
  have H := pair_card n l m (by omega) (by omega)
  have N : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have facl : (l.factorial:ℝ)≤720 := by
    exact_mod_cast (Nat.factorial_le hl').trans_eq (by decide : (6:ℕ).factorial=720)
  have facm : (m.factorial:ℝ)≤720 := by
    exact_mod_cast (Nat.factorial_le hm').trans_eq (by decide : (6:ℕ).factorial=720)
  have A : ((n-l+1:ℕ):ℝ)≤n := by exact_mod_cast (show n-l+1≤n by omega)
  have B : ((n-m+1:ℕ):ℝ)≤n := by exact_mod_cast (show n-m+1≤n by omega)
  have R := factor_ratio_bound n (l+m) hn (by omega)
  have hp : (2/(n:ℝ))≤1 := (div_le_one N).mpr (by exact_mod_cast (show 2≤n by omega))
  have R' := R.trans (pow_le_pow_of_le_one (by positivity) hp h)
  calc
    _ ≤ (((n-l+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ))^2*
      ((l.factorial:ℝ)*(m.factorial:ℝ)*((n-(l+m)).factorial:ℝ))/(n.factorial:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)
    _ = (((n-l+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ))^2*(l.factorial:ℝ)*(m.factorial:ℝ)*
      (((n-(l+m)).factorial:ℝ)/(n.factorial:ℝ)) := by ring
    _ ≤ ((n:ℝ)*n)^2*720*720*(2/(n:ℝ))^9 := by
      gcongr
    _ = _ := by field_simp [N.ne']; ring
lemma pairTypes_card : pairTypes.card ≤ 9 := by
  unfold pairTypes
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,Nat.card_Icc]
lemma pair_bound (n : ℕ) (hn : 24≤n) :
    normCount n (pairSet n) ≤ 2388787200 / (n:ℝ)^5 := by
  apply (normCount_biUnion _ _).trans
  calc
    _ ≤ ∑ _z ∈ pairTypes, 265420800/(n:ℝ)^5 := by
      apply sum_le_sum
      intro z hz
      have hh := mem_filter.mp hz
      obtain ⟨hl,hm⟩ := mem_product.mp hh.1
      exact norm_pair n z.1 z.2 hn (mem_Icc.mp hl).1 (mem_Icc.mp hl).2
        (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hh.2
    _ = (pairTypes.card:ℝ)*(265420800/(n:ℝ)^5) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 9*(265420800/(n:ℝ)^5) := mul_le_mul_of_nonneg_right (by exact_mod_cast pairTypes_card) (by positivity)
    _ = _ := by ring
lemma triple_bound (n : ℕ) (hn : 24≤n) :
    normCount n (tripleSet n) ≤ 56623104 / (n:ℝ)^5 := by
  have H := triple_card n (by omega)
  have N : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have N1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have A : ((n-4+1:ℕ):ℝ)≤n := by exact_mod_cast (show n-4+1≤n by omega)
  have R := factor_ratio_bound n 12 hn le_rfl
  calc
    _ ≤ (((n-4+1:ℕ):ℝ)^3)^2*(24^3*((n-12).factorial:ℝ))/(n.factorial:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (by norm_num [Nat.factorial] at H ⊢; exact H)
    _ = (((n-4+1:ℕ):ℝ)^3)^2*24^3*(((n-12).factorial:ℝ)/(n.factorial:ℝ)) := by ring
    _ ≤ ((n:ℝ)^3)^2*24^3*(2/(n:ℝ))^12 := by
      gcongr
    _ = 56623104/(n:ℝ)^6 := by field_simp [N.ne']; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (pow_pos N 5)
      calc (n:ℝ)^5 = (n:ℝ)^5*1 := by ring
           _ ≤ (n:ℝ)^5*(n:ℝ) := mul_le_mul_of_nonneg_left N1 (by positivity)
           _ = (n:ℝ)^6 := by ring
lemma error_bound (n : ℕ) (hn : 24≤n) :
    normCount n (errorSet n) ≤ 2500000000 / (n:ℝ)^5 := by
  have H := error_card n
  have R (S:Finset (Perm n)) : normCount n S = (S.card:ℝ)/(n.factorial:ℝ) := rfl
  have hh : normCount n (errorSet n)≤normCount n (middleSet n)+normCount n (pairSet n)+normCount n (tripleSet n) := by
    simp only [R,←add_div,←Nat.cast_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)
  have a := middle_bound n hn
  have b := pair_bound n hn
  have c := triple_bound n hn
  have e : (0:ℝ)≤1/(n:ℝ)^5 := by positivity
  simp only [div_eq_mul_inv,one_mul] at a b c e ⊢
  linarith only [hh,a,b,c,e]
end
end Blockwise
