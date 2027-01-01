import Forest
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Positivity
open Finset
namespace CompactChain
noncomputable section
lemma block_small (c d : Fin 8) (a : Block) (h : c ≠ d) :
    |∑ v : Block, sign (BlockSign.quad c v) * sign (BlockSign.quad d v) *
       sign (bdot a v)| ≤ 8 := by
  simp_rw [← sign_add]
  simpa only [sign,BlockSign.sg,Int.cast_pow,Int.cast_neg,Int.cast_one,bdot]
    using BlockSign.block c d h a

theorem correlation (i j : Color) (l : ℕ) (a : Layer l)
    (h : ¬(parity i=parity j ∧ branch i=branch j ∧ pol i=pol j)) :
    |∑ u : Layer l, wordSign i u * wordSign j u * wordChar a u| ≤
      d l / 8^(3+l/3) := by
  obtain ⟨k,hk,hne⟩ := type_diff h
  let e : Fin (3+l/3) ↪ Fin (9+l) :=
    ⟨fun r => ⟨3*r.val+k, by omega⟩,by
      intro r s he
      apply Fin.ext
      have hh := congrArg Fin.val he
      change 3*r.val+k = 3*s.val+k at hh
      omega⟩
  let T := univ.map e
  let f (r : Fin (9+l)) (v : Block) :=
    sign (BlockSign.quad (typeCode i r.val) v) *
    sign (BlockSign.quad (typeCode j r.val) v) * sign (bdot (a r) v)
  have he (r : Fin (9+l)) (hr : r ∈ T) : typeCode i r.val ≠ typeCode j r.val := by
    obtain ⟨s,_,rfl⟩ := mem_map.mp hr
    rw [class_mod i,class_mod j,show (e s).val%3 = k by change (3*s.val+k)%3=k;omega]
    exact hne
  have hb (r : Fin (9+l)) : |∑ v, f r v| * (if r ∈ T then (8:ℝ) else 1) ≤ 64 := by
    split_ifs with hr
    · have hsmall : |∑ v, f r v| ≤ 8 := block_small _ _ _ (he r hr)
      linarith
    · rw [mul_one]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp [f,abs_mul,abs_sign,card_block]
  have hcard : (∏ r : Fin (9+l), if r ∈ T then (8:ℝ) else 1) = 8^(3+l/3) := by
    rw [← Finset.prod_filter]
    simp [T,Finset.card_image_of_injective _ e.injective]
  have hp := Finset.prod_le_prod (s := univ)
    (f := fun r => |∑ v, f r v| * (if r ∈ T then (8:ℝ) else 1))
    (g := fun _ => (64:ℝ)) (fun r _ => by split_ifs <;> positivity) (fun r _ => hb r)
  rw [Finset.prod_mul_distrib,hcard,prod_const,card_univ,Fintype.card_fin] at hp
  have eq : (∑ u : Layer l, wordSign i u * wordSign j u * wordChar a u) =
      ∏ r, ∑ v, f r v := by
    rw [← sum_words f]
    simp only [wordSign,wordChar,f,Finset.prod_mul_distrib]
  rw [eq,Finset.abs_prod,le_div_iff₀ (by positivity)]
  exact hp
end
end CompactChain
