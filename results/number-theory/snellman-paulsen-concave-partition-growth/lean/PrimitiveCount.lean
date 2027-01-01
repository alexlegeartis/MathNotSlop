import PrimitiveBase
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open Finset
namespace SPCount

def rect (a b : ℕ) := (Ioc (a/2) a) ×ˢ (Ioc (b/2) b)
def mults (a d : ℕ) := (Ioc (a/2) a).filter (fun x => d ∣ x)
def bad (a b d : ℕ) := (mults a d) ×ˢ (mults b d)
lemma mults_bound (a d : ℕ) (hd : 0 < d) :
    (mults a d).card ≤ a/d - a/d/2 := by
  have he : a/2/d = a/d/2 := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm 2 d]
  have sub : mults a d ⊆ (Ioc (a/2/d) (a/d)).image (fun i => d*i) := by
    intro x hx
    obtain ⟨h,hh⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    refine mem_image.mpr ⟨x/d,mem_Ioc.mpr ⟨?_,Nat.div_le_div_right hu⟩,Nat.mul_div_cancel' hh⟩
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rwa [Nat.mul_comm,Nat.mul_div_cancel' hh]
  exact (card_le_card sub).trans (card_image_le.trans (by rw [Nat.card_Ioc,he]))

noncomputable def fac (d : ℕ) : ℝ := if d ≤ 64 then 33/64 else 1

lemma mults_real (a d : ℕ) (ha : 4096 ≤ a) (hd : 0 < d) :
    ((mults a d).card : ℝ) ≤ fac d * a / d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (le_div_iff₀ hd').mpr
  have hm := mults_bound a d hd
  have hu := Nat.div_mul_le_self a d
  unfold fac
  split_ifs with h
  · have hi : 2*(mults a d).card ≤ a/d + 1 := by
      generalize a / d = u at hm ⊢
      omega
    have H := Nat.mul_le_mul_right d hi
    rw [add_mul,one_mul] at H
    have h' : 64*((mults a d).card*d) ≤ 33*a := by
      rw [mul_assoc] at H
      omega
    have hr : (64:ℝ)*((mults a d).card*d:ℕ) ≤ 33*(a:ℝ) := by exact_mod_cast h'
    push_cast at hr
    linarith
  · rw [one_mul]
    exact_mod_cast (Nat.mul_le_mul_right d (hm.trans (Nat.sub_le _ _))).trans hu

noncomputable def weight (d : ℕ) : ℝ := (fac d)^2 / (d:ℝ)^2
private noncomputable def cap (m : ℕ) : ℝ :=
  if m ≤ 64 then (33/64)^2 * (3/4 - 1/(m:ℝ))
  else (33/64)^2 * (3/4 - 1/64) + 1/64 - 1/(m:ℝ)

private lemma cap_step (m : ℕ) (hm : 2 ≤ m) :
    cap m + weight (m+1) ≤ cap (m+1) := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have ht : 1/((m:ℝ)+1)^2 ≤ 1/(m:ℝ) - 1/((m:ℝ)+1) := by
    field_simp
    nlinarith
  unfold cap weight fac
  push_cast
  by_cases h : m < 64
  · simp only [if_pos (show m ≤ 64 by omega),if_pos (show m ≤ 63 by omega)]
    simp only [div_eq_mul_inv] at ht ⊢
    norm_num at ht ⊢
    linarith
  · by_cases e : m = 64
    · subst m; norm_num
    · simp only [if_neg (show ¬m ≤ 64 by omega),if_neg (show ¬m ≤ 63 by omega)]
      linarith

lemma total_weight (m : ℕ) (hm : 2 ≤ m) :
    ∑ d ∈ Icc 2 m, weight d ≤ 7/32 := by
  have H : ∑ d ∈ Icc 2 m, weight d ≤ cap m := by
    induction m,hm using Nat.le_induction with
    | base => norm_num [weight,fac,cap]
    | succ m hm ih =>
      have he : Icc 2 (m+1) = insert (m+1) (Icc 2 m) := by
        ext i
        simp only [mem_insert,mem_Icc]
        omega
      rw [he,sum_insert (by simp)]
      linarith [cap_step m hm]
  apply H.trans
  have hn : (0:ℝ) ≤ 1 / (m:ℝ) := by positivity
  unfold cap
  split <;> linarith

lemma bad_bound (a b d : ℕ) (ha : 4096 ≤ a) (hb : 4096 ≤ b) (hd : 0 < d) :
    ((bad a b d).card : ℝ) ≤ weight d * (a*b : ℝ) := by
  rw [bad,card_product,Nat.cast_mul]
  have h := mults_real a d ha hd
  refine (mul_le_mul h (mults_real b d hb hd) (by positivity)
    ((Nat.cast_nonneg _).trans h)).trans ?_
  unfold weight
  apply le_of_eq
  ring

lemma prim (a b : ℕ) (ha : 4096 ≤ a) (hb : 4096 ≤ b) :
    a*b/32 ≤ ((rect a b).filter (fun v => Nat.Coprime v.1 v.2)).card := by
  let G := (rect a b).filter (fun v => Nat.Coprime v.1 v.2)
  let T := (Icc 2 a).biUnion (bad a b)
  have sub : rect a b ⊆ G ∪ T := by
    intro v hv
    by_cases h : Nat.Coprime v.1 v.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
    obtain ⟨hx,hy⟩ := mem_product.mp hv
    have hp : 0 < v.1 := (Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1
    have hg := Nat.gcd_pos_of_pos_left v.2 hp
    have hn : Nat.gcd v.1 v.2 ≠ 1 := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨Nat.gcd v.1 v.2,
      mem_Icc.mpr ⟨by omega,(Nat.le_of_dvd hp (Nat.gcd_dvd_left _ v.2)).trans (mem_Ioc.mp hx).2⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hx,Nat.gcd_dvd_left _ _⟩,
        mem_filter.mpr ⟨hy,Nat.gcd_dvd_right _ _⟩⟩⟩)
  have ht : (T.card : ℝ) ≤ 7/32 * (a*b:ℝ) := by
    calc
      _ ≤ ∑ d ∈ Icc 2 a, ((bad a b d).card:ℝ) := by
        exact_mod_cast (show T.card ≤ ∑ d ∈ Icc 2 a, (bad a b d).card from card_biUnion_le)
      _ ≤ ∑ d ∈ Icc 2 a, weight d * (a*b:ℝ) := by
        apply sum_le_sum
        intro d hd
        exact bad_bound a b d ha hb (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hd).1)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (total_weight a (by omega)) (by positivity)
  have hu : (rect a b).card ≤ G.card + T.card := (card_le_card sub).trans (card_union_le _ _)
  have hr : a*b ≤ 4*(rect a b).card := by
    rw [rect,card_product,Nat.card_Ioc,Nat.card_Ioc]
    have H := Nat.mul_le_mul (show a ≤ 2*(a-a/2) by omega) (show b ≤ 2*(b-b/2) by omega)
    convert H using 1 <;> ring
  have he : (a:ℝ)*b ≤ 32*(G.card:ℝ) := by
    have H : (a:ℝ)*b ≤ 4*((G.card:ℝ)+T.card) := by exact_mod_cast hr.trans (Nat.mul_le_mul_left 4 hu)
    linarith
  have HH : a*b ≤ 32*G.card := by exact_mod_cast he
  change a*b/32 ≤ G.card
  omega
end SPCount
open Filter
namespace SP
lemma primitive_card : ∀ᶠ L : ℕ in atTop, ∀ j ∈ Finset.Icc 1 L, Q L ^2 /32 ≤ (P L j).card := by
  filter_upwards [eventually_ge_atTop 4] with L hL
  intro j hj
  have hj' := (Finset.mem_Icc.mp hj).2
  have ha : 4096 ≤ A L j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ 4*L+j)
  have hb : 4096 ≤ B L j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ 4*L-j)
  have he : Q L ^ 2 = A L j * B L j := by
    unfold Q A B
    rw [← pow_mul,← pow_add]; congr 1; omega
  rw [he]
  exact SPCount.prim _ _ ha hb
end SP
