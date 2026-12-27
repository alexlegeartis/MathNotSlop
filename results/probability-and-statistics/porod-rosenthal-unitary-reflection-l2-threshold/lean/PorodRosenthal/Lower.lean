import PorodRosenthal.Upper

/-! # Sharp lower bounds, including equality

Every sufficiently distant block of a summable family has arbitrarily small
mass. Our blocks have R^n or R entries, with an explicit lower bound for each.
-/

noncomputable section
open Finset Real
namespace PorodRosenthal

variable {n d m p w l R : ℕ} {u c : ℝ}

private lemma blocks (j : Fin n) (hc : 0 < c)
    (h : ∀ R : ℕ, 1 ≤ R → ∃ s : Finset (Tuple n), s.card = R^l ∧
      ∀ x ∈ s, (R : ℤ) ≤ x.val j ∧ c ≤ (R : ℝ)^l * term d u x) :
    ¬Summable (term (n := n) d u) := by
  intro hs
  obtain ⟨t,ht⟩ := summable_iff_vanishing.mp hs _ (Iio_mem_nhds hc)
  let R := (∑ x ∈ t, (x.val j).natAbs) + 1
  have hR : 1 ≤ R := Nat.le_add_left _ _
  obtain ⟨s,hcard,hm⟩ := h R hR
  have hdis : Disjoint s t := by
    refine disjoint_left.mpr (fun x hx hxt => ?_)
    have hle := single_le_sum (f := fun y : Tuple n => (y.val j).natAbs)
      (fun _ _ => Nat.zero_le _) hxt
    have hx' := (hm x hx).1
    dsimp [R] at hx'
    dsimp only at hle
    have hn : x.val j ≤ ((x.val j).natAbs : ℤ) := Int.le_natAbs
    omega
  have hlt : ∑ x ∈ s, term d u x < c := ht s hdis
  have hh := sum_le_sum (s := s) (f := fun _ => c)
    (g := fun x => (R : ℝ)^l * term d u x) (fun x hx => (hm x hx).2)
  rw [sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, ← mul_sum] at hh
  have hpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  exact hlt.not_ge (le_of_mul_le_mul_left hh (pow_pos hpos _))

private lemma scaled_lower {x : Tuple n} (hR : 1 ≤ R) (hu : 0 ≤ u) (hc : 0 < c)
    (hs : c ≤ |dd x.val univ (kernel d)| * (R : ℝ)^p)
    (hw : (R : ℝ)^w ≤ weight x.val) (he : (p : ℝ)*u ≤ (w : ℝ)+l) :
    c^u ≤ (R : ℝ)^l * term d u x := by
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h' : (0 : ℝ) < R := zero_lt_one.trans_le h
  have hh := rpow_le_rpow_of_exponent_le h he
  rw [rpow_natCast_mul h'.le, rpow_add h', rpow_natCast, rpow_natCast] at hh
  calc
    _ ≤ (|dd x.val univ (kernel d)| * (R : ℝ)^p)^u := rpow_le_rpow hc.le hs hu
    _ = |dd x.val univ (kernel d)|^u * ((R : ℝ)^p)^u :=
        mul_rpow (abs_nonneg _) (by positivity)
    _ ≤ |dd x.val univ (kernel d)|^u * (weight x.val * (R : ℝ)^l) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hw (by positivity)))
          (rpow_nonneg (abs_nonneg _) _)
    _ = _ := by unfold term; ring

private lemma denom_lower {x : Fin n → ℤ} (i : Fin n) (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ j, j ≠ i → r ≤ |(x i : ℝ) - x j|) :
    r^(n-1) ≤ |denom x univ i| := by
  rw [denom, abs_prod]
  have h := prod_le_prod (s := univ.erase i) (f := fun _ => r)
    (g := fun j => |(x i : ℝ) - x j|) (fun _ _ => hr)
      (fun j hj => hg j (mem_erase.mp hj).1)
  simpa only [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] using h

private lemma one_active {x : Tuple n} {a : Fin n}
    (h : ∀ i, i ≠ a → 0 < x.val i) (d : ℕ) :
    |dd x.val univ (kernel d)| * |denom x.val univ a| = |kernel d (x.val a)| := by
  rw [dd, sum_eq_single a]
  · rw [abs_div, div_mul_cancel₀ _ (denom_pos x.property.injective _ _).ne']
  · intro i _ hi
    rw [kernel_pos_node d (h i hi), zero_div]
  · simp

private lemma binomial_lower {z : ℤ} (hz : z ≤ -(R : ℤ)) (m : ℕ) :
    (R : ℝ)^m ≤ (m.factorial : ℝ) * |kernel (m+1) z| := by
  induction m with
  | zero => simp [kernel, show z ≤ 0 by omega]
  | succ m ih =>
    have h : (R : ℝ) ≤ -(z : ℝ) := by exact_mod_cast (show (R : ℤ) ≤ -z by omega)
    have he : (R : ℝ) ≤ |(m+1 : ℝ) - z| :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) m]) (le_abs_self _)
    have hs := congrArg abs (kernel_step m z)
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < m+1 by positivity)] at hs
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    calc
      _ ≤ ((m.factorial : ℝ)*|kernel (m+1) z|) * |(m+1 : ℝ) - z| :=
          mul_le_mul ih he (by positivity) (by positivity)
      _ = _ := by linear_combination -(m.factorial : ℝ) * hs

/-- A single active first node, with a denominator of degree m + p. -/
private lemma coefficient_lower {x : Tuple n} {a : Fin n} {C : ℝ}
    (hR : 1 ≤ R) (hC : 0 < C) (hp : ∀ i, i ≠ a → 0 < x.val i)
    (hn : (R : ℝ)^m ≤ C * |kernel d (x.val a)|)
    (hd : |denom x.val univ a| ≤ c * (R : ℝ)^(m+p)) (hc : 0 < c) :
    1 / (C*c) ≤ |dd x.val univ (kernel d)| * (R : ℝ)^p := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  rw [div_le_iff₀ (mul_pos hC hc)]
  apply le_of_mul_le_mul_left _ (pow_pos hr m)
  rw [mul_one]
  refine hn.trans ?_
  rw [← one_active hp d]
  calc
    _ ≤ C * (|dd x.val univ (kernel d)| * (c * (R : ℝ)^(m+p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hC.le
    _ = _ := by rw [pow_add]; ring


section Bands

/-- The i-th band starts at (3i − 2)R, with zero-based indexing. -/
private def band (R : ℕ) (f : Fin n → Fin R) (i : Fin n) : ℤ :=
  (i.val : ℤ) * (3*R) - 2*R + (f i).val

private lemma band_gap (f : Fin n → Fin R) {i j : Fin n} (h : i < j) :
    (R : ℤ) ≤ band R f j - band R f i := by
  have h' : (i.val : ℤ) + 1 ≤ j.val := by omega
  have hmul := mul_le_mul_of_nonneg_right h' (show (0 : ℤ) ≤ 3*R by positivity)
  unfold band
  rw [add_mul, one_mul] at hmul
  omega

private def bandMap (n R : ℕ) (hR : 1 ≤ R) : (Fin n → Fin R) ↪ Tuple n where
  toFun f := ⟨band R f, fun i j h => by have := band_gap f h; omega⟩
  inj' := by
    intro f g h
    funext i
    have he : band R f i = band R g i := congrArg (fun x : Tuple n => x.val i) h
    unfold band at he
    exact Fin.ext (by omega)

private lemma band_weight (f : Fin n → Fin R) :
    (R : ℝ)^((n-1)*n) ≤ weight (band R f) := by
  rw [pow_mul, weight]
  calc
    _ = ∏ _i : Fin n, (R : ℝ)^(n-1) := by simp
    _ ≤ _ := by
      refine prod_le_prod (fun _ _ => by positivity) fun i _ =>
        denom_lower i _ (by positivity) (fun j hj => ?_)
      rcases hj.lt_or_gt with h | h
      · exact (show (R : ℝ) ≤ (band R f i : ℝ) - band R f j by
          exact_mod_cast band_gap f h).trans (le_abs_self _)
      · rw [abs_sub_comm]
        exact (show (R : ℝ) ≤ (band R f j : ℝ) - band R f i by
          exact_mod_cast band_gap f h).trans (le_abs_self _)

variable [NeZero n]

private lemma band_nonzero (f : Fin n → Fin R) (i : Fin n) (hi : i ≠ 0) :
    (R : ℤ) ≤ band R f i := by
  have h : (1 : ℤ) ≤ i.val := by
    have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
    omega
  have hh := mul_le_mul_of_nonneg_right h (show (0 : ℤ) ≤ 3*R by positivity)
  unfold band
  rw [one_mul] at hh
  omega

private lemma band_denom (f : Fin n → Fin R) :
    |denom (band R f) univ 0| ≤ (3*(n : ℝ)+1)^(n-1) * (R : ℝ)^(n-1) := by
  rw [denom, abs_prod, ← mul_pow]
  have hg (i : Fin n) : |(band R f 0 : ℝ) - band R f i| ≤ (3*(n : ℝ)+1)*R := by
    have h : |band R f 0 - band R f i| ≤ (3*(n : ℤ)+1)*R := by
      have h₁ := mul_le_mul_of_nonneg_right (show (i.val : ℤ) ≤ n by omega)
        (show (0 : ℤ) ≤ 3*R by positivity)
      have h₂ : 0 ≤ (i.val : ℤ)*(3*R) := by positivity
      unfold band
      rw [Fin.val_zero, Nat.cast_zero, zero_mul, abs_le,
        show (3*(n : ℤ)+1)*R = (n : ℤ)*(3*R)+R by ring]
      constructor <;> omega
    exact_mod_cast h
  have h := prod_le_prod (s := univ.erase (0 : Fin n))
    (fun i _ => abs_nonneg ((band R f 0 : ℝ) - band R f i)) (fun i _ => hg i)
  simpa only [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] using h

/-- The all-large obstruction. The equality case also diverges. -/
theorem bands_diverge (hn : 2 ≤ n) (hd : p + (m+1) = n)
    (hu : 0 ≤ u) (h : u*p ≤ (n : ℝ)^2) : ¬Summable (term (n := n) (m+1) u) := by
  let j : Fin n := ⟨n-1,by omega⟩
  have hj : j ≠ 0 := by simp [j, Fin.ext_iff]; omega
  let C := (3*(n : ℝ)+1)^(n-1)
  let c := 1 / ((m.factorial : ℝ) * C)
  have hm : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hC : 0 < C := by unfold C; positivity
  have hc : 0 < c := by unfold c; positivity
  apply blocks (l := n) j (rpow_pos_of_pos hc u)
  intro R hR
  refine ⟨univ.map (bandMap n R hR), by simp, ?_⟩
  intro x hx
  obtain ⟨f,_,rfl⟩ := mem_map.mp hx
  refine ⟨band_nonzero f j hj, ?_⟩
  have hp (i : Fin n) (hi : i ≠ 0) : 0 < band R f i :=
    lt_of_lt_of_le (by omega : (0 : ℤ) < R) (band_nonzero f i hi)
  have hz : band R f 0 ≤ -(R : ℤ) := by
    unfold band
    rw [Fin.val_zero, Nat.cast_zero, zero_mul]
    omega
  apply scaled_lower (x := bandMap n R hR f) (p := p) hR hu hc _ (band_weight f)
  · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  · apply coefficient_lower (x := bandMap n R hR f) (a := 0) (m := m) hR hm hp
      (binomial_lower hz m) _ hC
    rw [show m + p = n-1 by omega]
    exact band_denom f

end Bands

section OneFar

/-- Keep the nodes 0, …, n−2 fixed and move only the last node j. -/
private def far (j : Fin n) (t : Fin R) (i : Fin n) : ℤ :=
  (i.val : ℤ) + if i = j then (R : ℤ) + t.val else 0

private def farMap (j : Fin n) (hj : ∀ i, i ≤ j) (R : ℕ) : Fin R ↪ Tuple n where
  toFun t := ⟨far j t, by
    intro a b hab
    have ha : a ≠ j := (lt_of_lt_of_le hab (hj b)).ne
    unfold far
    rw [if_neg ha]
    split <;> omega⟩
  inj' := by
    intro t s h
    have he : far j t j = far j s j := congrArg (fun x : Tuple n => x.val j) h
    simp [far] at he
    exact Fin.ext he

private lemma far_weight (j : Fin n) (hj : ∀ i, i ≤ j) (t : Fin R) :
    (R : ℝ)^((n-1)+(n-1)) ≤ weight (far j t) := by
  have hg (i : Fin n) (hi : i ≠ j) : (R : ℝ) ≤ |(far j t j : ℝ) - far j t i| := by
    have h : (R : ℤ) ≤ far j t j - far j t i := by
      have := hj i
      rw [far, far, if_pos rfl, if_neg hi]
      omega
    exact (show (R : ℝ) ≤ (far j t j : ℝ) - far j t i by exact_mod_cast h).trans (le_abs_self _)
  have hx : Function.Injective (far j t) := (farMap j hj R t).property.injective
  rw [pow_add, weight, ← mul_prod_erase _ (fun i => |denom (far j t) univ i|) (mem_univ j)]
  refine mul_le_mul (denom_lower j _ (by positivity) hg) ?_ (by positivity) (abs_nonneg _)
  have h (i : Fin n) (hi : i ∈ univ.erase j) : (R : ℝ) ≤ |denom (far j t) univ i| := by
    have hij := (mem_erase.mp hi).1
    rw [denom, abs_prod, ← mul_prod_erase _ (fun k => |(far j t i : ℝ) - far j t k|)
      (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), abs_sub_comm (far j t i : ℝ)]
    exact (hg i hij).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_prod
      (fun _ hk => int_gap (hx.ne (mem_erase.mp (mem_of_mem_erase hk)).1.symm))))
  simpa only [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    using prod_le_prod (s := univ.erase j) (f := fun _ => (R : ℝ)) (fun _ _ => by positivity) h

variable [NeZero n]

private lemma far_denom (j : Fin n) (hj : j ≠ 0) (t : Fin R) :
    |denom (far j t) univ 0| ≤ ((n : ℝ)+2) * (n : ℝ)^(n-2) * R := by
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from (Nat.zero_le _).trans_lt t.isLt)
  have hmem : j ∈ univ.erase (0 : Fin n) := mem_erase.mpr ⟨hj, mem_univ j⟩
  have h0 : far j t 0 = 0 := by simp [far, hj.symm]
  rw [denom, abs_prod, ← mul_prod_erase _ (fun k => |(far j t 0 : ℝ) - far j t k|) hmem]
  have h₁ : |(far j t 0 : ℝ) - far j t j| ≤ ((n : ℝ)+2)*R := by
    rw [h0, Int.cast_zero, zero_sub, abs_neg]
    rw [far, if_pos rfl]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hjn : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
    have ht : (t.val : ℝ) ≤ R := by exact_mod_cast t.isLt.le
    linarith [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) n)]
  have h₂ (i : Fin n) (hi : i ∈ (univ.erase 0).erase j) :
      |(far j t 0 : ℝ) - far j t i| ≤ (n : ℝ) := by
    rw [h0, Int.cast_zero, zero_sub, abs_neg]
    simp only [far, if_neg (mem_erase.mp hi).1, add_zero, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i.val)]
    exact_mod_cast i.isLt.le
  have h₃ := prod_le_prod (s := (univ.erase 0).erase j) (fun i _ =>
    abs_nonneg ((far j t 0 : ℝ) - far j t i)) h₂
  rw [prod_const, card_erase_of_mem hmem, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, Nat.sub_sub] at h₃
  rw [mul_right_comm ((n : ℝ)+2)]
  exact mul_le_mul h₁ h₃ (prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)

/-- One escaping node forces u > 2n−1, including in the delta case. -/
theorem far_diverge (hn : 2 ≤ n) (d : ℕ) (hu : 0 ≤ u) (h : u ≤ 2*(n : ℝ)-1) :
    ¬Summable (term (n := n) d u) := by
  let j : Fin n := ⟨n-1,by omega⟩
  have hj : j ≠ 0 := by simp [j, Fin.ext_iff]; omega
  have hmax (i : Fin n) : i ≤ j := by change i.val ≤ n - 1; omega
  let C := ((n : ℝ)+2)*(n : ℝ)^(n-2)
  have hC : 0 < C := by have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
                        unfold C; positivity
  have hc : (0 : ℝ) < 1 / (1*C) := by positivity
  apply blocks (l := 1) j (rpow_pos_of_pos hc u)
  intro R hR
  refine ⟨univ.map (farMap j hmax R), by simp, ?_⟩
  intro x hx
  obtain ⟨t,_,rfl⟩ := mem_map.mp hx
  have h0 : far j t 0 = 0 := by simp [far, hj.symm]
  have hp (i : Fin n) (hi : i ≠ 0) : 0 < far j t i := by
    have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
    unfold far
    split <;> omega
  refine ⟨show (R : ℤ) ≤ far j t j by rw [far, if_pos rfl]; omega, ?_⟩
  apply scaled_lower (x := farMap j hmax R t) (p := 1) hR hu hc _ (far_weight j hmax t)
  · rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  · apply coefficient_lower (x := farMap j hmax R t) (a := 0) (m := 0) hR one_pos hp _ _ hC
    · change (R : ℝ)^0 ≤ 1 * |kernel d (far j t 0)|
      simp [h0]
    · rw [zero_add, pow_one]
      exact far_denom j hj t

end OneFar

/-- Sharp criterion for the centered series, valid for every integer d in range. -/
theorem centered_iff (hn : 2 ≤ n) (hp : 0 < p) (hd : p + d = n) (hu : 0 ≤ u) :
    Summable (term (n := n) d u) ↔ (n : ℝ)^2 < u*p ∧ 2*(n : ℝ)-1 < u := by
  haveI : NeZero n := ⟨by omega⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro hs
    have h₂ := lt_of_not_ge (fun h => far_diverge hn d hu h hs)
    refine ⟨?_,h₂⟩
    cases d with
    | zero =>
      have hp' : p = n := by omega
      rw [hp', sq]
      exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
    | succ m => exact lt_of_not_ge (fun h => bands_diverge hn hd hu h hs)
  · rintro ⟨h₁,h₂⟩
    exact converges hp hd (by linarith) h₁ h₂

end PorodRosenthal
