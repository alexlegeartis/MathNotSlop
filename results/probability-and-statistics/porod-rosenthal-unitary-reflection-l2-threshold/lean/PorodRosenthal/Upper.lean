import PorodRosenthal.Basic

/-!
# Convergence by comparison with a product of p-series

Let c be the smallest log-radius in a set of the p largest radii, and let
eᵢ be the excess over c, truncated below at zero. In log Vandermonde squared,
the common part c has multiplicity at most n(n−1), each excess at most 2(n−1).
This single estimate gives both thresholds without a decomposition into shells.
-/

noncomputable section
open Finset Real
namespace PorodRosenthal

variable {n p d : ℕ} {u b : ℝ}

/-- Strictly increasing integer tuples, with no restriction on signs. -/
abbrev Tuple (n : ℕ) := {x : Fin n → ℤ // StrictMono x}

/-- Squared Vandermonde in symmetric form. -/
def weight (x : Fin n → ℤ) : ℝ := ∏ i, |denom x univ i|

lemma weight_pos {x : Fin n → ℤ} (hx : Function.Injective x) :
    0 < weight x := prod_pos fun _ _ => denom_pos hx _ _

/-- The centered series, with u standing for the entire exponent 2k. -/
def term (d : ℕ) (u : ℝ) (x : Tuple n) : ℝ :=
  |dd x.val univ (kernel d)| ^ u * weight x.val

lemma term_nonneg (d : ℕ) (u : ℝ) (x : Tuple n) : 0 ≤ term d u x :=
  mul_nonneg (rpow_nonneg (abs_nonneg _) _) (weight_pos x.property.injective).le

private lemma largest (L : Fin n → ℝ) (hp : 0 < p) (hpn : p ≤ n) :
    ∃ t : Finset (Fin n), t.card = p ∧ ∃ j ∈ t,
      (∀ i ∈ t, L j ≤ L i) ∧ (∀ i ∉ t, L i ≤ L j) := by
  obtain ⟨t,ht,hm⟩ := exists_max_image (powersetCard p (univ : Finset (Fin n)))
    (fun t => ∑ i ∈ t, L i) (powersetCard_nonempty.mpr (by simpa using hpn))
  have ht' := (mem_powersetCard.mp ht).2
  obtain ⟨j,hj,hmin⟩ := exists_min_image t L (card_pos.mp (by omega))
  refine ⟨t,ht',j,hj,hmin,fun i hi => ?_⟩
  have hn : i ∉ t.erase j := fun h => hi (mem_of_mem_erase h)
  have h := hm (insert i (t.erase j)) (mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_insert_of_notMem hn, card_erase_add_one hj, ht']⟩)
  rw [sum_insert hn, sum_erase_eq_sub hj] at h
  linarith

private lemma gap_le (z w : ℤ) : |(z : ℝ) - w| ≤ max (rad z) (rad w) := by
  have h₁ := le_max_left (rad z) (rad w)
  have h₂ := le_max_right (rad z) (rad w)
  have a := (abs_le.mp h₁)
  have b := (abs_le.mp h₂)
  exact abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

private lemma log_weight {x : Fin n → ℤ} (hx : Function.Injective x)
    {c : ℝ} {e : Fin n → ℝ} (he : ∀ i, 0 ≤ e i)
    (hl : ∀ i, log (rad (x i)) ≤ c + e i) :
    log (weight x) ≤ (n : ℝ) * (n-1) * c + 2 * (n-1) * ∑ i, e i := by
  have hgap (i j : Fin n) (hj : j ∈ univ.erase i) :
      0 < |(x i : ℝ) - x j| := zero_lt_one.trans_le (int_gap (hx.ne (mem_erase.mp hj).1.symm))
  rw [weight, log_prod (fun i _ => (denom_pos hx univ i).ne')]
  calc
    _ ≤ ∑ i, ∑ j ∈ univ.erase i, (c + e i + e j) := by
      refine sum_le_sum (fun i _ => ?_)
      rw [denom, abs_prod, log_prod (fun j hj => (hgap i j hj).ne')]
      refine sum_le_sum (fun j hj => (log_le_log (hgap i j hj) (gap_le _ _)).trans ?_)
      rcases le_total (rad (x i)) (rad (x j)) with h | h
      · rw [max_eq_right h]
        linarith [hl j, he i]
      · rw [max_eq_left h]
        linarith [hl i, he j]
    _ = _ := by
      simp only [sum_erase_eq_sub (mem_univ _), sum_add_distrib, sum_sub_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      ring

/-- The comparison keeps a factor of radius^(-b) for each coordinate. -/
theorem weight_comparison {x : Fin n → ℤ} (hx : Function.Injective x)
    (hp : 0 < p) (hpn : p ≤ n) (hb : 1 < b)
    (hu₁ : (n : ℝ)*(n-1) + b*n ≤ u*p) (hu₂ : 2*((n : ℝ)-1) + b ≤ u) :
    ∃ t : Finset (Fin n), t.card = p ∧
      weight x * (∏ i, rad (x i) ^ b) ≤ (∏ i ∈ t, rad (x i)) ^ u := by
  let L (i : Fin n) := log (rad (x i))
  obtain ⟨t,ht,j,hj,hmin,hmax⟩ := largest L hp hpn
  let c := L j
  let e (i : Fin n) := max 0 (L i - c)
  have hc : 0 ≤ c := log_nonneg (rad_one _)
  have he (i : Fin n) : 0 ≤ e i := le_max_left _ _
  have hl (i : Fin n) : L i ≤ c + e i := by
    have : L i - c ≤ e i := le_max_right _ _
    linarith
  have htop : (∑ i ∈ t, L i) = (p : ℝ)*c + ∑ i, e i := by
    have hzero : ∑ i ∈ t, e i = ∑ i, e i := by
      refine sum_subset (subset_univ _) fun i _ h => ?_
      exact max_eq_left (sub_nonpos.mpr (hmax i h))
    rw [← hzero]
    calc
      _ = ∑ i ∈ t, (c + e i) := by
        refine sum_congr rfl (fun i hi => ?_)
        rw [show e i = L i - c from max_eq_right (sub_nonneg.mpr (hmin i hi))]
        ring
      _ = _ := by rw [sum_add_distrib, sum_const, ht, nsmul_eq_mul]
  have hsum : ∑ i, L i ≤ (n : ℝ)*c + ∑ i, e i := by
    simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      using sum_le_sum (s := univ) (fun i _ => hl i)
  have hw := log_weight hx he hl
  have hprod : 0 < ∏ i, rad (x i) ^ b := prod_pos fun _ _ => rpow_pos_of_pos (rad_pos _) _
  refine ⟨t,ht,(log_le_log_iff (mul_pos (weight_pos hx) hprod)
    (rpow_pos_of_pos (prod_rad_pos _ _) _)).mp ?_⟩
  rw [log_mul (weight_pos hx).ne' hprod.ne', log_prod
    (fun _ _ => (rpow_pos_of_pos (rad_pos _) _).ne'), log_rpow (prod_rad_pos _ _),
    log_prod (fun _ _ => (rad_pos _).ne')]
  simp only [log_rpow (rad_pos _), ← mul_sum]
  change log (weight x) + b * ∑ i, L i ≤ u * ∑ i ∈ t, L i
  rw [htop]
  linarith only [hw, mul_le_mul_of_nonneg_left hsum (show 0 ≤ b by linarith),
    mul_le_mul_of_nonneg_right hu₁ hc, mul_le_mul_of_nonneg_right hu₂ (sum_nonneg (s := univ)
      (fun i _ => he i))]


private lemma product_summable (hb : 1 < b) :
    Summable (fun x : Fin n → ℤ => ∏ i, 1 / rad (x i) ^ b) := by
  let f : ℤ → ℝ := fun z => 1 / rad z ^ b
  have hf : Summable f := by
    have hh : Function.Injective (fun z : ℤ => 2*z - 1) := by
      intro z w h
      dsimp at h
      omega
    simpa only [Function.comp_def, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
      rpow_neg (abs_nonneg _), one_div, f, rad] using (summable_abs_int_rpow hb).comp_injective hh
  have hn (z : ℤ) : 0 ≤ f z := one_div_nonneg.mpr (rpow_pos_of_pos (rad_pos _) _).le
  refine summable_of_sum_le (c := ∏ _ : Fin n, ∑' z, f z)
    (fun x => prod_nonneg fun _ _ => hn _) (fun S => ?_)
  let t (i : Fin n) := S.image (fun x => x i)
  have hs : S ⊆ Fintype.piFinset t :=
    fun x hx => Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, f (x i) :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => hn _)
    _ = ∏ i, ∑ z ∈ t i, f z := (prod_univ_sum t (fun _ => f)).symm
    _ ≤ _ := prod_le_prod (fun _ _ => sum_nonneg fun _ _ => hn _)
        (fun _ _ => hf.sum_le_tsum _ (fun _ _ => hn _))

/-- Both strict inequalities supply room for a product of convergent p-series. -/
theorem converges (hp : 0 < p) (hd : p + d = n) (hu : 0 < u)
    (h₁ : (n : ℝ)^2 < u*p) (h₂ : 2*(n : ℝ)-1 < u) :
    Summable (term (n := n) d u) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨b,hb,hb'⟩ := exists_between (show (1 : ℝ) <
    min ((u*p - (n : ℝ)*(n-1))/n) (u-2*((n : ℝ)-1)) by
      rw [lt_min_iff, lt_div_iff₀ hn]
      constructor <;> linarith)
  rw [lt_min_iff, lt_div_iff₀ hn] at hb'
  let C := (4 : ℝ)^n * 2^d
  have hsum := ((product_summable (n := n) hb).comp_injective
    (Subtype.val_injective (p := fun x : Fin n → ℤ => StrictMono x))).mul_left (C ^ u)
  refine Summable.of_nonneg_of_le (term_nonneg _ _) (fun x => ?_) hsum
  obtain ⟨t,ht,hw⟩ := weight_comparison x.property.injective hp (by omega) hb
    (u := u) (by linarith [hb'.1]) (by linarith [hb'.2])
  have hh := kernel_bound (d := d) x.property.injective (subset_univ t)
    (by rw [ht,card_univ,Fintype.card_fin,hd])
  rw [card_univ, Fintype.card_fin] at hh
  change term d u x ≤ C ^ u * ∏ i, 1 / rad (x.val i) ^ b
  rw [prod_div_distrib, prod_const_one, ← mul_div_assoc, mul_one, le_div_iff₀
    (prod_pos fun _ _ => rpow_pos_of_pos (rad_pos _) _), term, mul_assoc]
  calc
    _ ≤ |dd x.val univ (kernel d)| ^ u * (∏ i ∈ t, rad (x.val i)) ^ u :=
        mul_le_mul_of_nonneg_left hw (rpow_nonneg (abs_nonneg _) _)
    _ = (|dd x.val univ (kernel d)| * ∏ i ∈ t, rad (x.val i)) ^ u :=
        (mul_rpow (abs_nonneg _) (prod_rad_pos _ _).le).symm
    _ ≤ _ := rpow_le_rpow (mul_nonneg (abs_nonneg _) (prod_rad_pos _ _).le) hh hu.le

end PorodRosenthal
