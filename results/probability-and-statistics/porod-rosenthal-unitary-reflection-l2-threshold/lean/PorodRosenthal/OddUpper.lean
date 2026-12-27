import PorodRosenthal.OddKernel
import PorodRosenthal.Upper

/-! # Uniform bound for odd angular exponents -/

noncomputable section
open Finset Real
namespace PorodRosenthal.Half

variable {ι : Type*} [DecidableEq ι] {x : ι → ℤ} {s t : Finset ι} {j : ι}
variable {e M : ℝ}

/-- Trade an arbitrarily small power of the largest radius for summability in r. -/
private lemma trade (he : 0 < e) (he' : e ≤ 1) (r : ℕ) (z : ℤ) (hm : rad z ≤ M) :
    A r ^ e * rad z ≤ 2 * (A r + |(z : ℝ)|) * M^e := by
  have ha := A_pos r
  have hr := rad_pos z
  rcases le_total (A r) (rad z) with h | h
  · rw [mul_comm]
    exact mul_le_mul (rad_le z r) (rpow_le_rpow ha.le (h.trans hm) he.le)
      (by positivity) (by positivity)
  · have hq := rpow_le_rpow_of_exponent_ge (div_pos hr ha) ((div_le_one ha).mpr h) he'
    rw [rpow_one, div_rpow hr.le ha.le] at hq
    field_simp at hq
    have h₁ := rpow_le_rpow hr.le hm he.le
    have h₂ : A r ≤ 2*(A r + |(z : ℝ)|) := by linarith [abs_nonneg (z : ℝ)]
    exact le_trans (by linarith only [hq] : A r^e * rad z ≤ A r * rad z^e)
      (mul_le_mul h₂ h₁ (by positivity) (by positivity))

private lemma side_prod (he : 0 < e) (he' : e ≤ 1) (r : ℕ)
    (hm : ∀ i ∈ s, rad (x i) ≤ M) (hj : j ∈ s) (ht : t = s.erase j) (hp : t.Nonempty) :
    A r ^ (e+1) * (∏ i ∈ t, rad (x i)) ≤
      2^t.card * M^e * ∏ i ∈ s, (A r + |(x i : ℝ)|) := by
  have ha := A_pos r
  obtain ⟨i,hi⟩ := hp
  have him : rad (x i) ≤ M := hm i (mem_of_mem_erase (ht ▸ hi))
  have hm' := (rad_pos _).trans_le him
  let B (l : ι) := A r + |(x l : ℝ)|
  have hB (l : ι) : 0 < B l := by unfold B; positivity
  have htail : (∏ k ∈ t.erase i, rad (x k)) ≤ ∏ k ∈ t.erase i, 2 * B k :=
    prod_le_prod (fun _ _ => (rad_pos _).le) (fun _ _ => rad_le _ _)
  calc
    _ = A r * (A r ^ e * rad (x i)) * (∏ k ∈ t.erase i, rad (x k)) := by
        rw [rpow_add_one ha.ne', ← mul_prod_erase _ (fun k => rad (x k)) hi]
        ring
    _ ≤ B j * (2 * B i * M^e) * (∏ k ∈ t.erase i, 2 * B k) := by
        exact mul_le_mul (mul_le_mul (le_add_of_nonneg_right (abs_nonneg _))
          (trade he he' r _ him) (mul_nonneg (by positivity) (rad_pos _).le) (hB _).le)
          htail (prod_rad_pos _ _).le (by have := hB j; have := hB i; positivity)
    _ = _ := by
        change _ = 2^t.card * M^e * ∏ i ∈ s, B i
        rw [← mul_prod_erase _ B hj, ← ht, ← mul_prod_erase _ B hi,
          prod_mul_distrib, prod_const, ← card_erase_add_one hi, pow_succ]
        ring

noncomputable def Z (e : ℝ) : ℝ := ∑' r, major e r

lemma Z_pos (he : 0 < e) : 0 < Z e :=
  (major_summable he).tsum_pos (fun r => by unfold major; have := A_pos r; positivity) 0
    (by unfold major; have := A_pos 0; positivity)

private lemma H_side (hx : Function.Injective x) (he : 0 < e) (he' : e ≤ 1)
    (hm : ∀ i ∈ s, rad (x i) ≤ M) (hj : j ∈ s) (ht : t = s.erase j)
    (hp : t.Nonempty) {b : ℝ} (hb : |b| = 1) (hs : ∀ i ∈ s, |(x i : ℝ)| = b*x i) :
    |dd x s H| * (∏ i ∈ t, rad (x i)) ≤ 2^t.card * M^e * Z e := by
  have hc : 1 < s.card := by
    have := card_pos.mpr hp
    rw [ht, card_erase_of_mem hj] at this
    omega
  have hR := prod_rad_pos x t
  rw [← abs_of_pos hR, ← abs_mul, ← Real.norm_eq_abs]
  refine ((hasSum_dd_H s x).mul_right _).norm_le_of_bounded
    ((major_summable he).hasSum.mul_left _) (fun r => ?_)
  have ha := A_pos r
  have hd : 0 < ∏ i ∈ s, (A r + |(x i : ℝ)|) := prod_pos fun _ _ => by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hR, piece_side hx hc r hs, abs_neg, abs_div,
    abs_pow, abs_neg, hb, one_pow, abs_of_pos hd, major]
  field_simp
  linarith only [side_prod he he' r hm hj ht hp]

lemma H_bound (hx : Function.Injective x) (he : 0 < e) (he' : e ≤ 1)
    (hm : ∀ i ∈ s, rad (x i) ≤ M) (ht : t ⊆ s) (hc : t.card + 1 = s.card) :
    |dd x s H| * (∏ i ∈ t, rad (x i)) ≤ 4^t.card * M^e * Z e := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    obtain ⟨j,hj,hjt⟩ := exists_mem_notMem_of_card_lt_card (show t.card < s.card by omega)
    have hM := (rad_pos _).trans_le (hm j hj)
    have hz := Z_pos he
    have hte : t = s.erase j := by
      apply eq_of_subset_of_card_le
      · exact fun k hk => mem_erase.mpr ⟨fun e => hjt (e ▸ hk), ht hk⟩
      rw [card_erase_of_mem hj]
      omega
    by_cases hp : t.Nonempty
    · by_cases hall : ∀ i ∈ s, kernel 1 (x i) = kernel 1 (x j)
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) t.card)
          (rpow_pos_of_pos hM e).le) hz.le)
        by_cases h : x j ≤ 0
        · apply H_side hx he he' hm hj hte hp (b := -1) (by norm_num)
          intro i hi
          have hi' := hall i hi
          have hi'' : x i ≤ 0 := by by_contra hn; simp [kernel, h, hn] at hi'
          rw [abs_of_nonpos (by exact_mod_cast hi'' : (x i : ℝ) ≤ 0), neg_one_mul]
        · apply H_side hx he he' hm hj hte hp (b := 1) (by norm_num)
          intro i hi
          have hi' := hall i hi
          have hi'' : 0 ≤ x i := by
            by_contra hn
            simp [kernel, h, (lt_of_not_ge hn).le] at hi'
          rw [abs_of_nonneg (by exact_mod_cast hi'' : (0 : ℝ) ≤ x i), one_mul]
      push Not at hall
      obtain ⟨i,hi,hij⟩ := hall
      have hi' : i ∈ t := by
        rw [hte]
        exact mem_erase.mpr ⟨by rintro rfl; exact hij rfl, hi⟩
      have minor (k) (hk : k ∈ s) (hkt : t.erase i ⊆ s.erase k) :
          |dd x (s.erase k) H| * (∏ l ∈ t.erase i, rad (x l)) ≤
            4 ^ (t.erase i).card * M^e * Z e :=
        ih _ (erase_ssubset hk) (fun _ h => hm _ (mem_of_mem_erase h)) hkt
          (by rw [card_erase_of_mem hi', card_erase_of_mem hk]; have := card_pos.mpr hp; omega)
      have h₁ := minor j hj (by rw [← hte]; exact erase_subset _ _)
      have h₂ := minor i hi (erase_subset_erase _ ht)
      have hprod := (prod_rad_pos x (t.erase i)).le
      have h' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (crossing hij) (abs_nonneg (dd x s H))) hprod
      rw [← mul_prod_erase _ (fun i => rad (x i)) hi', ← mul_assoc]
      apply h'.trans
      have hdiff := mul_le_mul_of_nonneg_right
        (abs_sub (dd x (s.erase j) H) (dd x (s.erase i) H)) hprod
      rw [← dd_diff hx _ hi hj, abs_mul] at hdiff
      rw [← card_erase_add_one hi', pow_succ]
      linarith only [h₁,h₂,hdiff]
    · have ht' := not_nonempty_iff_eq_empty.mp hp
      have hs : s = {j} := by rw [← insert_erase hj, ← hte, ht']; rfl
      rw [ht', hs]
      simp only [dd, denom, sum_singleton, erase_singleton, prod_empty, div_one, mul_one,
        card_empty, pow_zero, one_mul, ← Real.norm_eq_abs]
      refine (hasSum_piece _).norm_le_of_bounded ((major_summable he).hasSum.mul_left _)
        (fun r => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (piece_nonneg _ _), mul_comm]
      exact (piece_bound he he' r _).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (rad_pos _).le (hm j hj) he.le) (by unfold major; have := A_pos r; positivity))


lemma oddKernel_bound (hx : Function.Injective x) {m : ℕ} (he : 0 < e) (he' : e ≤ 1)
    (hm : ∀ i ∈ s, rad (x i) ≤ M) (ht : t ⊆ s) (hc : t.card + (m+1) = s.card) :
    |dd x s (oddKernel (m+1))| * (∏ i ∈ t, rad (x i)) ≤
      ((m+2).factorial : ℝ) * 4^s.card * M^e * Z e := by
  induction m generalizing s t with
  | zero =>
    have hM : 0 < M := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
      exact (rad_pos _).trans_le (hm i hi)
    have hz := Z_pos he
    have hs : oddKernel (0+1) = H := by funext z; simp [oddKernel, poly]
    rw [hs]
    apply (H_bound hx he he' hm ht hc).trans
    have hh : (4 : ℝ)^t.card ≤ 4^s.card := pow_le_pow_right₀ (by norm_num) (card_le_card ht)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hh.trans (le_mul_of_one_le_left (by positivity) (by norm_num [Nat.factorial])))
      (by positivity)) hz.le
  | succ m ih =>
    obtain ⟨j,hj,hjt⟩ := exists_mem_notMem_of_card_lt_card (show t.card < s.card by omega)
    have hM := (rad_pos _).trans_le (hm j hj)
    have hz := Z_pos he
    have h₁ := ih (s := s) (t := insert j t) hm (insert_subset hj ht)
      (by rw [card_insert_of_notMem hjt]; omega)
    rw [prod_insert hjt] at h₁
    have h₂ := ih (s := s.erase j) (t := t) (fun _ h => hm _ (mem_of_mem_erase h))
      (fun k hk => mem_erase.mpr ⟨fun e => hjt (e ▸ hk), ht hk⟩)
      (by rw [card_erase_of_mem hj]; omega)
    have h₃ : (4 : ℝ)^(s.erase j).card ≤ 4^s.card :=
      pow_le_pow_right₀ (by norm_num) (card_le_card (erase_subset _ _))
    have h₄ := h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)) hz.le)
    have hf : oddKernel (m+1+1) = fun z => (A m - z) * oddKernel (m+1) z := by
      funext z
      simp only [oddKernel, poly, prod_range_succ]
      ring
    have hr : |A m - x j| ≤ (m+2 : ℝ)*rad (x j) := by
      have h := mul_le_mul_of_nonneg_left (rad_one (x j))
        (show (0 : ℝ) ≤ m+1 by positivity)
      unfold A
      linarith [abs_sub ((m : ℝ)+1/2) (x j : ℝ), abs_le_rad (x j),
        abs_of_pos (by positivity : (0 : ℝ) < m + 1/2), rad_one (x j)]
    have hprod := (prod_rad_pos x t).le
    rw [hf, dd_affine hx hj]
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hprod).trans
    rw [abs_mul, Nat.factorial_succ (m+2), Nat.cast_mul, Nat.cast_succ, Nat.cast_add,
      Nat.cast_ofNat]
    have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr
      (abs_nonneg (dd x s (oddKernel (m+1))))) hprod
    linarith only [h₄,h₅, mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ m+2 by positivity)]

lemma odd_zero_bound (hx : Function.Injective x) (hs : 0 < s.card) :
    |dd x s (oddKernel 0)| * (∏ i ∈ s, rad (x i)) ≤ 6 ^ s.card := by
  have hg (i : ι) : 1/2 ≤ |1/2 + (x i : ℝ)| := by
    rcases le_or_gt 0 (x i) with h | h
    · have : (0 : ℝ) ≤ x i := by exact_mod_cast h
      exact le_trans (by linarith : (1 : ℝ)/2 ≤ 1/2 + x i) (le_abs_self _)
    · have : (x i : ℝ) ≤ -1 := by exact_mod_cast (show x i ≤ -1 by omega)
      exact le_trans (by linarith : (1 : ℝ)/2 ≤ -(1/2 + (x i : ℝ))) (neg_le_abs _)
  have h (i : ι) : 0 < |1/2 + (x i : ℝ)| := lt_of_lt_of_le (by norm_num) (hg i)
  have he := dd_pole hx hs (1/2) 1 (fun i _ => by rw [one_mul]; exact abs_pos.mp (h i))
  simp only [one_mul] at he
  have ho : oddKernel 0 = fun z : ℤ => 1 / (1/2 + z : ℝ) := rfl
  rw [ho, he, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_prod, div_mul_eq_mul_div,
    one_mul, div_le_iff₀ (prod_pos (fun i _ => h i)), ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => (rad_pos _).le) fun i _ => ?_
  rw [rad, abs_le]
  constructor <;> linarith [hg i, le_abs_self (1/2 + (x i : ℝ)), neg_le_abs (1/2 + (x i : ℝ))]

variable {n p d : ℕ} {u : ℝ}

def oddTerm (d : ℕ) (u : ℝ) (x : Tuple n) :=
  |dd x.val univ (oddKernel d)| ^ u * weight x.val

private lemma uniform (hp : 0 < p) (hd : p + d = n) (he : 0 < e) (he' : e ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Tuple n) (t : Finset (Fin n)), t.card = p →
      |dd x.val univ (oddKernel d)| * (∏ i ∈ t, rad (x.val i)) ≤
        C * (∏ i, rad (x.val i))^e := by
  have hrad (x : Tuple n) (i : Fin n) : rad (x.val i) ≤ ∏ k, rad (x.val k) := by
    rw [← mul_prod_erase _ (fun k => rad (x.val k)) (mem_univ i)]
    exact le_mul_of_one_le_right (rad_pos _).le (one_le_prod fun _ _ => rad_one _)
  cases d with
  | zero =>
    refine ⟨6^n, by positivity, fun x t ht => ?_⟩
    have htu : t = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ, Fintype.card_fin]; omega)
    rw [htu]
    have h := odd_zero_bound (s := univ) x.property.injective (by simp; omega)
    rw [card_univ, Fintype.card_fin] at h
    exact h.trans (le_mul_of_one_le_right (by positivity)
      (one_le_rpow (one_le_prod fun _ _ => rad_one _) he.le))
  | succ m =>
    have hz := Z_pos he
    refine ⟨((m+2).factorial : ℝ) * 4^n * Z e, by positivity, fun x t ht => ?_⟩
    have h := oddKernel_bound (m := m) x.property.injective he he' (fun i _ => hrad x i)
      (subset_univ t) (by rw [ht, card_univ, Fintype.card_fin,hd])
    rw [card_univ, Fintype.card_fin, mul_right_comm _ _ (Z e)] at h
    exact h


theorem odd_converges (hp : 0 < p) (hd : p + d = n) (hu : 0 < u)
    (h₁ : (n : ℝ)^2 < u*p) (h₂ : 2*(n : ℝ)-1 < u) :
    Summable (oddTerm (n := n) d u) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨b,hb,hb'⟩ := exists_between (show (1 : ℝ) <
    min ((u*p - (n : ℝ)*(n-1))/n) (u-2*((n : ℝ)-1)) by
      rw [lt_min_iff, lt_div_iff₀ hn]
      constructor <;> linarith)
  rw [lt_min_iff, lt_div_iff₀ hn] at hb'
  obtain ⟨e,he,he'⟩ := exists_between (show (0 : ℝ) < min 1 ((b-1)/u) by
    rw [lt_min_iff, lt_div_iff₀ hu]
    constructor <;> linarith)
  rw [lt_min_iff, lt_div_iff₀ hu] at he'
  obtain ⟨C,hC,hh⟩ := uniform hp hd he he'.1.le
  have hsum := ((product_summable (n := n) (show 1 < b-e*u by linarith [he'.2])).comp_injective
    (Subtype.val_injective (p := fun x : Fin n → ℤ => StrictMono x))).mul_left (C ^ u)
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg
    (rpow_nonneg (abs_nonneg _) _) (weight_pos x.property.injective).le) (fun x => ?_) hsum
  obtain ⟨t,ht,hw⟩ := weight_comparison x.property.injective hp (by omega) hb
    (u := u) (by linarith [hb'.1]) (by linarith [hb'.2])
  let P := ∏ i, rad (x.val i)
  let T := ∏ i ∈ t, rad (x.val i)
  let D := |dd x.val univ (oddKernel d)|
  have hP : 0 < P := prod_rad_pos _ _
  have hT : 0 < T := prod_rad_pos _ _
  have hD : 0 ≤ D := abs_nonneg _
  have hh' := rpow_le_rpow (mul_nonneg hD hT.le) (hh x t ht) hu.le
  rw [mul_rpow hD hT.le, mul_rpow hC.le (rpow_pos_of_pos hP e).le, ← rpow_mul hP.le] at hh'
  rw [finset_prod_rpow _ _ (fun _ _ => (rad_pos _).le)] at hw
  change D^u * weight x.val ≤ C^u * ∏ i, 1 / rad (x.val i) ^ (b-e*u)
  rw [prod_div_distrib, prod_const_one, finset_prod_rpow _ _ (fun _ _ => (rad_pos _).le),
    rpow_sub hP, one_div, inv_div, ← mul_div_assoc, le_div_iff₀ (rpow_pos_of_pos hP b), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hw (rpow_nonneg hD _)).trans hh'

end PorodRosenthal.Half
