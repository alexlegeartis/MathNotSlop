import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Porod–Rosenthal prize series
The variables in the estimates are the centered nodes `x i = λ i - a`.
The parameter `d = N - 1 - 2*a` makes the exceptional lower index `-1`
explicit. We prove a uniform rational bound without a logarithmic loss.
-/

noncomputable section
open Finset
namespace PorodRosenthal

variable {ι : Type*} [DecidableEq ι]

/-- Truncated binomial, with the constant-term convention at d = 0. -/
def kernel : ℕ → ℤ → ℝ
  | 0, z => if z = 0 then 1 else 0
  | m+1, z => if z ≤ 0 then (((-z).toNat + m).choose m : ℝ) else 0

@[simp] lemma kernel_zero (d : ℕ) : kernel d 0 = 1 := by
  cases d <;> simp [kernel]

lemma kernel_pos_node (d : ℕ) {z : ℤ} (hz : 0 < z) : kernel d z = 0 := by
  cases d <;> simp [kernel, hz.ne', not_le.mpr hz]

lemma kernel_step (m : ℕ) (z : ℤ) :
    kernel (m+2) z * (m+1 : ℝ) = (m+1-z : ℝ) * kernel (m+1) z := by
  by_cases hz : z ≤ 0
  · simp only [kernel, if_pos hz, ← Nat.add_assoc]
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq ((-z).toNat + m) m)
    push_cast at h
    rw [show (((-z).toNat : ℕ) : ℝ) = -(z : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hz)] at h
    rw [← h]
    ring
  · simp [kernel, hz]

/-- Twice the distance to the separating half-integer. -/
def rad (z : ℤ) : ℝ := |2 * (z : ℝ) - 1|

lemma rad_one (z : ℤ) : 1 ≤ rad z := by
  rcases le_or_gt z 0 with h | h
  · have hz : (z : ℝ) ≤ 0 := by exact_mod_cast h
    exact le_trans (by linarith : (1 : ℝ) ≤ -(2 * (z : ℝ) - 1)) (neg_le_abs _)
  · have hz : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
    exact le_trans (by linarith : (1 : ℝ) ≤ 2 * (z : ℝ) - 1) (le_abs_self _)

lemma rad_pos (z : ℤ) : 0 < rad z := zero_lt_one.trans_le (rad_one z)

lemma rad_factor (z : ℤ) (m : ℕ) : |(m+1 : ℝ)-z| ≤ (m+1 : ℝ)*rad z := by
  have h := rad_one z
  have h₁ : 2 * (z : ℝ) - 1 ≤ rad z := le_abs_self _
  have h₂ : -(2 * (z : ℝ) - 1) ≤ rad z := neg_le_abs _
  have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]

def denom (x : ι → ℤ) (s : Finset ι) (i : ι) : ℝ :=
  ∏ j ∈ s.erase i, ((x i : ℝ) - x j)

def dd (x : ι → ℤ) (s : Finset ι) (f : ℤ → ℝ) : ℝ :=
  ∑ i ∈ s, f (x i) / denom x s i

variable {x : ι → ℤ} {s t : Finset ι} {i j : ι}

lemma dd_erase (hx : Function.Injective x) (f : ℤ → ℝ) (hj : j ∈ s) :
    dd x (s.erase j) f =
      ∑ i ∈ s, ((x i : ℝ) - x j) * (f (x i) / denom x s i) := by
  rw [← add_sum_erase _ (fun i => ((x i : ℝ) - x j) * (f (x i) / denom x s i)) hj,
    sub_self, zero_mul, zero_add]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨hij, _⟩ := mem_erase.mp hi
  have hn : (x i : ℝ) - x j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.ne hij)
  have hd : denom x s i = ((x i : ℝ) - x j) * denom x (s.erase j) i := by
    unfold denom
    rw [erase_right_comm, mul_prod_erase _ (fun j => (x i : ℝ) - x j) (mem_erase.mpr ⟨hij.symm, hj⟩)]
  rw [hd, ← mul_div_assoc, mul_div_mul_left _ _ hn]

lemma dd_diff (hx : Function.Injective x) (f : ℤ → ℝ) (hi : i ∈ s) (hj : j ∈ s) :
    ((x i : ℝ) - x j) * dd x s f = dd x (s.erase j) f - dd x (s.erase i) f := by
  rw [dd_erase hx f hj, dd_erase hx f hi, dd, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

lemma dd_step (hx : Function.Injective x) (m : ℕ) (hj : j ∈ s) :
    (m+1 : ℝ) * dd x s (kernel (m+2)) =
      ((m+1 : ℝ) - x j) * dd x s (kernel (m+1)) - dd x (s.erase j) (kernel (m+1)) := by
  rw [dd_erase hx _ hj, dd, dd, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← mul_div_assoc, mul_comm _ (kernel _ _), kernel_step]
  ring

private lemma dd_constant (hx : Function.Injective x) {f : ℤ → ℝ} {c : ℝ}
    (hc : ∀ i ∈ s, f (x i) = c) (hs : 0 < s.card) :
    dd x s f = if s.card = 1 then c else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp he
      simp [dd, denom, hc i (mem_singleton_self i)]
    rw [if_neg he]
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < s.card by omega)
    have minor (k) (hk : k ∈ s) :
        dd x (s.erase k) f = if s.card - 1 = 1 then c else 0 := by
      rw [ih _ (erase_ssubset hk) (fun l hl => hc l (mem_of_mem_erase hl))
        (by rw [card_erase_of_mem hk]; omega), card_erase_of_mem hk]
    have hd := dd_diff hx f hi hj
    rw [minor _ hi, minor _ hj, sub_self] at hd
    exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hx.ne hij))

omit [DecidableEq ι] in
lemma prod_rad_pos (x : ι → ℤ) (s : Finset ι) : 0 < ∏ i ∈ s, rad (x i) :=
  prod_pos fun _ _ => rad_pos _

private lemma crossing {u v : ℤ} (h : kernel 1 u ≠ kernel 1 v) :
    rad u ≤ 2 * |(u : ℝ) - v| := by
  have hu (z : ℤ) (hz : z ≤ 0) : (z : ℝ) ≤ 0 := by exact_mod_cast hz
  have hv (z : ℤ) (hz : ¬z ≤ 0) : (1 : ℝ) ≤ z := by
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  by_cases h₁ : u ≤ 0 <;> by_cases h₂ : v ≤ 0
  · simp [kernel, h₁, h₂] at h
  · unfold rad
    rw [abs_le]
    constructor <;> linarith [hu u h₁, hv v h₂, neg_le_abs ((u : ℝ) - v)]
  · unfold rad
    rw [abs_le]
    constructor <;> linarith [hv u h₁, hu v h₂, le_abs_self ((u : ℝ) - v)]
  · simp [kernel, h₁, h₂] at h

/-- For the step function, delete two nodes on opposite sides of the cut.
Choose one of them outside the prescribed product. -/
lemma step_bound (hx : Function.Injective x) (ht : t ⊆ s) (hc : t.card + 1 = s.card) :
    |dd x s (kernel 1)| * (∏ i ∈ t, rad (x i)) ≤ 4 ^ t.card := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    obtain ⟨j,hj,hjt⟩ := exists_mem_notMem_of_card_lt_card (show t.card < s.card by omega)
    have he : s.erase j = t := by
      symm
      apply eq_of_subset_of_card_le
      · exact fun k hk => mem_erase.mpr ⟨fun e => hjt (e ▸ hk), ht hk⟩
      rw [card_erase_of_mem hj]
      omega
    by_cases hall : ∀ i ∈ s, kernel 1 (x i) = kernel 1 (x j)
    · rw [dd_constant hx hall (by omega)]
      by_cases hs : s.card = 1
      · have h0 : t = ∅ := card_eq_zero.mp (by omega)
        simp [hs, h0, kernel]
        split <;> norm_num
      · rw [if_neg hs, abs_zero, zero_mul]
        positivity
    push Not at hall
    obtain ⟨i,hi,hij⟩ := hall
    have hi' : i ∈ t := by
      rw [← he]
      exact mem_erase.mpr ⟨by rintro rfl; exact hij rfl, hi⟩
    have minor (k) (hk : k ∈ s) (hkt : t.erase i ⊆ s.erase k) :
        |dd x (s.erase k) (kernel 1)| * (∏ l ∈ t.erase i, rad (x l)) ≤ 4 ^ (t.erase i).card :=
      ih _ (erase_ssubset hk) hkt (by rw [card_erase_of_mem hi', card_erase_of_mem hk]
                                      have := card_pos.mpr ⟨i,hi'⟩
                                      omega)
    have h₁ := minor j hj (by rw [he]; exact erase_subset _ _)
    have h₂ := minor i hi (erase_subset_erase _ ht)
    have hp := (prod_rad_pos x (t.erase i)).le
    rw [← mul_prod_erase _ (fun i => rad (x i)) hi', ← mul_assoc]
    calc
      _ ≤ |dd x s (kernel 1)| * (2 * |(x i : ℝ) - x j|) * (∏ l ∈ t.erase i, rad (x l)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (crossing hij) (abs_nonneg _)) hp
      _ = 2 * |dd x (s.erase j) (kernel 1) - dd x (s.erase i) (kernel 1)| *
            (∏ l ∈ t.erase i, rad (x l)) := by rw [← dd_diff hx _ hi hj, abs_mul]; ring
      _ ≤ 2 * (|dd x (s.erase j) (kernel 1)| + |dd x (s.erase i) (kernel 1)|) *
            (∏ l ∈ t.erase i, rad (x l)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)) hp
      _ ≤ 4 ^ t.card := by
        have heq : (4 : ℝ) ^ t.card = 4 ^ (t.erase i).card * 4 := by
          rw [← pow_succ, card_erase_add_one hi']
        rw [heq]
        linarith


lemma int_gap {u v : ℤ} (h : u ≠ v) : 1 ≤ |(u : ℝ) - v| := by
  rcases h.lt_or_gt with hl | hl
  · have h' : (u : ℝ) + 1 ≤ v := by exact_mod_cast (show u + 1 ≤ v by omega)
    exact le_trans (by linarith : (1 : ℝ) ≤ -((u : ℝ) - v)) (neg_le_abs _)
  · have h' : (v : ℝ) + 1 ≤ u := by exact_mod_cast (show v + 1 ≤ u by omega)
    exact le_trans (by linarith : (1 : ℝ) ≤ (u : ℝ) - v) (le_abs_self _)

lemma denom_pos (hx : Function.Injective x) (s : Finset ι) (i : ι) :
    0 < |denom x s i| := by
  rw [denom, abs_prod]
  exact prod_pos fun _ hj => zero_lt_one.trans_le (int_gap (hx.ne (mem_erase.mp hj).1.symm))

lemma delta_bound (hx : Function.Injective x) (s : Finset ι) :
    |dd x s (kernel 0)| * (∏ i ∈ s, rad (x i)) ≤ 4 ^ s.card := by
  by_cases h : ∃ j ∈ s, x j = 0
  · obtain ⟨j,hj,hz⟩ := h
    have hh : dd x s (kernel 0) = 1 / denom x s j := by
      rw [dd, sum_eq_single_of_mem j hj]
      · rw [hz, kernel_zero]
      · intro i _ hij
        have hi : x i ≠ 0 := hz ▸ hx.ne hij
        simp [kernel, hi]
    rw [hh, abs_div, abs_one, div_mul_eq_mul_div, one_mul, div_le_iff₀ (denom_pos hx s j),
      ← mul_prod_erase _ (fun i => rad (x i)) hj, hz, show rad 0 = 1 by norm_num [rad], one_mul,
      denom, abs_prod]
    calc
      _ ≤ ∏ i ∈ s.erase j, (4 * |(x j : ℝ) - x i|) := by
        refine prod_le_prod (fun _ _ => (rad_pos _).le) ?_
        intro i hi
        have hg := int_gap (hx.ne (mem_erase.mp hi).1.symm)
        rw [hz, Int.cast_zero, zero_sub, abs_neg] at hg ⊢
        rw [rad, abs_le]
        constructor <;> linarith [le_abs_self (x i : ℝ), neg_le_abs (x i : ℝ)]
      _ ≤ _ := by
        rw [prod_mul_distrib, prod_const]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (card_le_card (erase_subset _ _))) (prod_nonneg fun _ _ => abs_nonneg _)
  · have hz : dd x s (kernel 0) = 0 := by
      exact sum_eq_zero fun i hi => by simp [kernel, show x i ≠ 0 from fun e => h ⟨i,hi,e⟩]
    rw [hz, abs_zero, zero_mul]
    positivity

/-- Uniform bound for *every* prescribed set of `s.card - d` coordinates.
No separation of adjacent nodes or comparability of their sizes is required. -/
theorem kernel_bound (hx : Function.Injective x) {d : ℕ} (ht : t ⊆ s)
    (hc : t.card + d = s.card) :
    |dd x s (kernel d)| * (∏ i ∈ t, rad (x i)) ≤ 4 ^ s.card * 2 ^ d := by
  induction d generalizing s t with
  | zero =>
    have he := eq_of_subset_of_card_le ht (by omega)
    simpa [he] using delta_bound hx s
  | succ d ih =>
    cases d with
    | zero =>
      refine (step_bound hx ht hc).trans ?_
      rw [← hc, pow_succ, pow_one]
      linarith [show (0 : ℝ) < 4 ^ t.card by positivity]
    | succ m =>
      obtain ⟨j,hj,hjt⟩ := exists_mem_notMem_of_card_lt_card (show t.card < s.card by omega)
      have h₁ := ih (s := s) (t := insert j t) (insert_subset hj ht)
        (by rw [card_insert_of_notMem hjt]; omega)
      rw [prod_insert hjt] at h₁
      have h₂ := ih (s := s.erase j) (t := t)
        (fun k hk => mem_erase.mpr ⟨fun e => hjt (e ▸ hk), ht hk⟩)
        (by rw [card_erase_of_mem hj]; omega)
      have ha : (0 : ℝ) < m+1 := by positivity
      have hb : (4 : ℝ) ^ (s.erase j).card * 2 ^ (m+1) ≤ 4 ^ s.card * 2 ^ (m+1) := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (card_le_card (erase_subset _ _))) (by positivity)
      have h₃ := h₂.trans (hb.trans (le_mul_of_one_le_left (by positivity)
        (show (1 : ℝ) ≤ m+1 by simp)))
      apply le_of_mul_le_mul_left _ ha
      rw [← mul_assoc, ← abs_of_pos ha, ← abs_mul, dd_step hx _ hj, abs_of_pos ha]
      calc
        _ ≤ (|(m+1 : ℝ)-x j| * |dd x s (kernel (m+1))| + |dd x (s.erase j) (kernel (m+1))|) *
            (∏ i ∈ t, rad (x i)) := by
          apply mul_le_mul_of_nonneg_right _ (prod_rad_pos _ _).le
          rw [← abs_mul]
          exact abs_sub _ _
        _ ≤ ((m+1 : ℝ) * rad (x j) * |dd x s (kernel (m+1))| + |dd x (s.erase j) (kernel (m+1))|) *
            (∏ i ∈ t, rad (x i)) :=
          mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right
            (rad_factor (x j) m) (abs_nonneg _)) le_rfl) (prod_rad_pos _ _).le
        _ ≤ _ := by
          rw [pow_succ (2 : ℝ) (m+1)]
          linarith only [mul_le_mul_of_nonneg_left h₁ ha.le, h₃]

end PorodRosenthal
