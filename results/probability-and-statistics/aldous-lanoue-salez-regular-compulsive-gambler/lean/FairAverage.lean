import Race
import Prefix
import Mathlib.Data.Fintype.BigOperators

open Finset
open scoped BigOperators
namespace ALS

noncomputable def fairLaw (m : ℕ) : Law (Fin m→Bool) := by
  classical
  refine ⟨fun _=>1/(2:ℝ)^m,fun _=>by positivity,?_⟩
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun]
  simp

noncomputable def avgWord {m : ℕ} (f : (Fin m→Bool)→ℝ) : ℝ := expectation (fairLaw m) f

theorem avg_prod (m : ℕ) (f : Fin m→Bool→ℝ) :
    avgWord (fun w=>∏ i, f i (w i)) = ∏ i,(f i true+f i false)/2 := by
  classical
  unfold avgWord expectation fairLaw
  simp only [← Finset.mul_sum]
  rw [← Fintype.prod_sum]
  have h : (∏ i : Fin m, ∑ b : Bool, f i b)=∏ i, (f i true+f i false) := by simp [Fintype.sum_bool]
  rw [h,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

noncomputable def bitWeight (c : Bool) (x : ℝ) (b : Bool) : ℝ := if b=c then 1 else x

theorem bit_prod {m : ℕ} (T : Finset (Fin m)) (w : Fin m→Bool) (c : Bool) (x : ℝ) :
    (∏ i∈T,bitWeight c x (w i)) = x^(T.filter (fun i=>w i≠c)).card := by
  classical
  rw [← Finset.prod_const,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hh : w i=c <;> simp [bitWeight,hh]

/-- Fair independent bits: a prescribed finite set of coordinates and a
disjoint finite set weighted by a factor x on the opposite colour. -/
theorem avg_fixed_weight {m : ℕ} (F T : Finset (Fin m)) (hFT : Disjoint F T)
    (desired : Fin m→Bool) (c : Bool) (x : ℝ) :
    avgWord (fun w=>ind (∀ i∈F,w i=desired i) * x^(T.filter (fun i=>w i≠c)).card) =
      (1/2:ℝ)^F.card * ((1+x)/2)^T.card := by
  classical
  let f : Fin m→Bool→ℝ := fun i b =>
    (if i∈F then ind (b=desired i) else 1)*(if i∈T then bitWeight c x b else 1)
  have he (w : Fin m→Bool) : ∏ i, f i (w i) =
      ind (∀ i∈F,w i=desired i) * x^(T.filter (fun i=>w i≠c)).card := by
    dsimp [f]
    rw [Finset.prod_mul_distrib,Finset.prod_ite_mem_eq F,Finset.prod_ite_mem_eq T,bit_prod]
    congr 1
    unfold ind
    by_cases h : ∀ i∈F, w i=desired i
    · rw [if_pos h]
      exact prod_eq_one (fun i hi=>if_pos (h i hi))
    · rw [if_neg h]
      push Not at h
      obtain ⟨i,hi,hne⟩ := h
      exact prod_eq_zero hi (if_neg hne)
  have hh : avgWord (fun w=>ind (∀ i∈F,w i=desired i) * x^(T.filter (fun i=>w i≠c)).card) =
      avgWord (fun w=>∏ i, f i (w i)) := by congr 1; funext w; exact (he w).symm
  rw [hh,avg_prod]
  have hl (i : Fin m) : (f i true+f i false)/2 =
      (if i∈F then 1/2 else 1)*(if i∈T then (1+x)/2 else 1) := by
    by_cases hF : i∈F
    · have hT : i∉T := fun ht=>Finset.disjoint_left.mp hFT hF ht
      cases hd : desired i <;> norm_num [f,ind,hF,hT,hd]
    · by_cases hT : i∈T
      · cases c <;> simp [f,bitWeight,hF,hT] <;> ring
      · norm_num [f,hF,hT]
  simp_rw [hl]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_mem_eq F,Finset.prod_ite_mem_eq T,Finset.prod_const,Finset.prod_const]

theorem opposite_iff (b c : Bool) : b≠c ↔ b=(!c) := by cases b <;> cases c <;> decide

end ALS
