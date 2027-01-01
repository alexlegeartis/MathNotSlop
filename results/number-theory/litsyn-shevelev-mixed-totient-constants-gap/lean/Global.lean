import Tail

noncomputable section
open scoped BigOperators Topology
open Filter Finset

namespace LS

abbrev Params := ℕ → Option ℕ

abbrev Primes := {n : ℕ // n.Prime}

def factor (k : Params) (p : ℕ) : ℝ :=
  if p.Prime then F (p : ℝ) (k p) else 1

def a (k : Params) : ℝ := (∏' p : ℕ, factor k p) / 2

def A : ℝ := a (fun _ => some 0)

def B : ℝ := a (fun _ => none)

def aPrime (k : Primes → Option ℕ) : ℝ :=
  (∏' p : Primes, F ((p.val : ℕ) : ℝ) (k p)) / 2

def extend (k : Primes → Option ℕ) (n : ℕ) : Option ℕ :=
  if h : n.Prime then k ⟨n,h⟩ else none

theorem a_eq_prime (k : Params) : a k = aPrime (fun p => k p.val) := by
  unfold a aPrime
  have he : (∏' n : ℕ, factor k n) = ∏' n : ℕ,
      {n : ℕ | n.Prime}.mulIndicator (fun n => F (n:ℝ) (k n)) n := by
    apply tprod_congr
    intro n
    by_cases hn : n.Prime <;> simp [factor, Set.mulIndicator, hn]
  rw [he, ← _root_.tprod_subtype]
  rfl

theorem aPrime_eq_a (k : Primes → Option ℕ) : aPrime k = a (extend k) := by
  rw [a_eq_prime]
  have h : (fun p : Primes => extend k p.val) = k := by
    funext p
    simp [extend, p.property]
  rw [h]

theorem factor_pos (k : Params) (p : ℕ) : 0 < factor k p := by
  unfold factor
  split_ifs with hp
  · exact F_pos (by exact_mod_cast hp.two_le) _
  · norm_num

theorem factor_le_one (k : Params) (p : ℕ) : factor k p ≤ 1 := by
  unfold factor
  split_ifs with hp
  · exact F_le_one (by exact_mod_cast hp.two_le) _
  · norm_num

theorem factor_min_le (k : Params) (p : ℕ) :
    factor (fun _ => none) p ≤ factor k p := by
  unfold factor
  split_ifs with hp
  · exact F_ge_low (by exact_mod_cast hp.two_le) _
  · rfl

theorem factor_le_max (k : Params) (p : ℕ) :
    factor k p ≤ factor (fun _ => some 0) p := by
  unfold factor
  split_ifs with hp
  · exact F_le_binary (by exact_mod_cast hp.two_le) _
  · rfl

theorem factor_multipliable (k : Params) : Multipliable (factor k) :=
  bounded_multipliable _ (fun p => (factor_pos k p).le) (factor_le_one k)

theorem endpoints (k : Params) : B ≤ a k ∧ a k ≤ A := by
  unfold A B a
  constructor
  · have h := tprod_mono_bounded (f := factor (fun _ => none)) (g := factor k)
      (fun p => (factor_pos _ p).le) (factor_min_le k) (factor_le_one k)
    linarith
  · have h := tprod_mono_bounded (f := factor k) (g := factor (fun _ => some 0))
      (fun p => (factor_pos _ p).le) (factor_le_max k) (factor_le_one _)
    linarith

def everyFactor (n : ℕ) : ℝ := if 2 ≤ n then low (n : ℝ) else 1

theorem everyFactor_bounds (n : ℕ) : 0 ≤ everyFactor n ∧ everyFactor n ≤ 1 := by
  unfold everyFactor
  split_ifs with hn
  · exact ⟨(low_pos (by exact_mod_cast hn)).le, low_le_one (by exact_mod_cast hn)⟩
  · norm_num

theorem everyFactor_le_min (n : ℕ) : everyFactor n ≤ factor (fun _ => none) n := by
  by_cases hn : n.Prime
  · simp [everyFactor, factor, hn, hn.two_le, F]
  · simpa [factor, hn] using (everyFactor_bounds n).2

theorem low_prefix (N : ℕ) :
    ∏ j ∈ range N, low ((j:ℝ)+2) = ((N:ℝ)+2)/(2*((N:ℝ)+1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, low]
    push_cast
    have h1 : (N:ℝ)+1 ≠ 0 := by positivity
    have h2 : (N:ℝ)+2 ≠ 0 := by positivity
    have h3 : (N:ℝ)+1+1 ≠ 0 := by positivity
    field_simp [h1,h2,h3]
    <;> ring

theorem everyFactor_product_lower : (1:ℝ)/2 ≤ ∏' n : ℕ, everyFactor n := by
  have hj (j : ℕ) : (2:ℝ) ≤ (j:ℝ)+2 := by
    have h : 0 ≤ (j:ℝ) := by positivity
    linarith
  have hh : ∀ j : ℕ, 0 ≤ low ((j:ℝ)+2) := fun j =>
    (low_pos (hj j)).le
  have hh' : ∀ j : ℕ, low ((j:ℝ)+2) ≤ 1 := fun j =>
    low_le_one (hj j)
  have ht := (bounded_multipliable _ hh hh').hasProd
  have hprefix : (1:ℝ)/2 ≤ ∏' j : ℕ, low ((j:ℝ)+2) := by
    apply ge_of_tendsto' ht.tendsto_prod_nat
    intro N
    rw [low_prefix]
    have h1 : 0 < 2*((N:ℝ)+1) := by positivity
    rw [le_div_iff₀ h1]
    linarith
  have hshift : (fun j : ℕ => everyFactor (j+2)) =
      (fun j : ℕ => low ((j:ℝ)+2)) := by
    funext j
    simp [everyFactor, Nat.cast_add, show 2 ≤ j+2 by omega]
  have hs : HasProd (fun j : ℕ => everyFactor (j+2))
      (∏' j : ℕ, low ((j:ℝ)+2)) := hshift ▸ ht
  have hfull := hs.prod_range_mul (k := 2)
  have hfin : ∏ j ∈ range 2, everyFactor j = 1 := by
    norm_num [Finset.prod_range_succ, everyFactor]
  rw [hfin, one_mul] at hfull
  rwa [hfull.tprod_eq]

theorem B_pos : 0 < B := by
  have h := everyFactor_product_lower.trans
    (tprod_mono_bounded (f := everyFactor) (g := factor (fun _ => none))
      (fun n => (everyFactor_bounds n).1) everyFactor_le_min (factor_le_one _))
  unfold B a
  linarith

theorem A_pos : 0 < A := B_pos.trans_le (endpoints _).2

def ratio (k : Params) (p : ℕ) : ℝ :=
  factor k p / factor (fun _ => some 0) p

theorem ratio_nonneg (k : Params) (p : ℕ) : 0 ≤ ratio k p :=
  div_nonneg (factor_pos k p).le (factor_pos _ p).le

theorem ratio_le_one (k : Params) (p : ℕ) : ratio k p ≤ 1 :=
  (div_le_one (factor_pos _ p)).mpr (factor_le_max k p)

theorem ratio_factorization (k : Params) : a k = A * ∏' p : ℕ, ratio k p := by
  have he : ∀ p, factor k p = factor (fun _ => some 0) p * ratio k p := by
    intro p
    unfold ratio
    field_simp [ne_of_gt (factor_pos (fun _ => some 0) p)]
  unfold A a
  rw [show (∏' p : ℕ, factor k p) = ∏' p : ℕ,
    factor (fun _ => some 0) p * ratio k p from tprod_congr he]
  rw [(factor_multipliable _).tprod_mul
    (bounded_multipliable _ (ratio_nonneg k) (ratio_le_one k))]
  ring

def Good (k : Params) : Prop :=
  k 2 = some 0 ∧ k 3 = some 0 ∧ k 5 = some 0 ∧ k 7 = some 0

def firstFour : Finset ℕ := {2,3,5,7}

theorem prime_le_seven_cases (p : ℕ) (hp : p.Prime) (hle : p ≤ 7) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have he : (range 8).filter Nat.Prime = firstFour := by decide
  have hm : p ∈ (range 8).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  rw [he] at hm
  simpa [firstFour] using hm

theorem bad_first_ratio_bound (k : Params) {p : ℕ}
    (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (hk : k p ≠ some 0) : ratio k p < (9963:ℝ)/10000 := by
  have hprime : p.Prime := by
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have h := ratio_nonbinary h2 hk
  have hb : U (p:ℝ)/L (p:ℝ) < (9963:ℝ)/10000 := by
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [U, L]
  unfold ratio factor
  simp only [hprime, if_true]
  exact h.trans_lt hb

theorem bad_gap (k : Params) (hbad : ¬ Good k) :
    a k < (9963:ℝ)/10000 * A := by
  have hex : ∃ p : ℕ, (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) ∧ k p ≠ some 0 := by
    by_contra! h
    apply hbad
    exact ⟨h 2 (Or.inl rfl), h 3 (Or.inr (Or.inl rfl)),
      h 5 (Or.inr (Or.inr (Or.inl rfl))), h 7 (Or.inr (Or.inr (Or.inr rfl)))⟩
  obtain ⟨p,hp,hk⟩ := hex
  have hR : (∏' n : ℕ, ratio k n) ≤ ratio k p := by
    simpa using tprod_le_finite ({p}:Finset ℕ) (ratio_nonneg k) (ratio_le_one k)
  have hlt := hR.trans_lt (bad_first_ratio_bound k hp hk)
  rw [ratio_factorization]
  nlinarith [mul_lt_mul_of_pos_left hlt A_pos]

theorem good_ratio_bound (k : Params) (hk : Good k) (p : ℕ) :
    1-deficit p ≤ ratio k p := by
  by_cases hp : p.Prime
  · by_cases h : 7 < p
    · simp [deficit, hp, h, ratio, factor]
      exact sub_le_iff_le_add.mp (ratio_ge_tail (p := (p:ℝ)) (by exact_mod_cast hp.two_le) (k p))
    · have hcase := prime_le_seven_cases p hp (by omega)
      have hkp : k p = some 0 := by
        rcases hcase with rfl | rfl | rfl | rfl
        exact hk.1
        exact hk.2.1
        exact hk.2.2.1
        exact hk.2.2.2
      have ht : 0 < F (p:ℝ) (some 0) := F_pos (by exact_mod_cast hp.two_le) _
      simp [deficit, h, ratio, factor, hp, hkp, ne_of_gt ht]
  · simp [deficit, ratio, factor, hp]

theorem good_gap (k : Params) (hk : Good k) :
    (9966:ℝ)/10000 * A < a k := by
  have hR := tail_product_bound.trans
    (tprod_mono_bounded (f := fun n => 1-deficit n) (g := ratio k)
      (fun n => sub_nonneg.mpr (deficit_le_one n)) (good_ratio_bound k hk)
      (ratio_le_one k))
  have hlt : (9966:ℝ)/10000 < ∏' n : ℕ, ratio k n := by linarith
  rw [ratio_factorization]
  nlinarith [mul_lt_mul_of_pos_left hlt A_pos]

theorem disjoint_bands (k : Params) :
    a k < (9963:ℝ)/10000 * A ∨ (9966:ℝ)/10000 * A < a k := by
  by_cases hk : Good k
  · exact Or.inr (good_gap k hk)
  · exact Or.inl (bad_gap k hk)

theorem A_large : (11:ℝ)/10 * B < A := by
  let c : ℝ := L 2 / low 2
  let mult : ℕ → ℝ := fun p => if p=2 then c else 1
  let f : ℕ → ℝ := fun p => factor (fun _ => none) p * mult p
  have hc : (11:ℝ)/10 < c := by norm_num [c, L, low]
  have hcmp : ∀ p, f p ≤ factor (fun _ => some 0) p := by
    intro p
    by_cases hp : p=2
    · subst p
      have h2 : Nat.Prime 2 := by decide
      have hL := local_one_ge_L (p := 2) (by norm_num)
      have he : f 2 = L 2 := by
        simp [f,mult,factor,h2,F,c]
        field_simp [ne_of_gt (low_pos (p := 2) (by norm_num))]
      rw [he]
      simpa [factor,h2,F] using hL
    · simp [f,mult,hp]
      exact factor_le_max _ p
  have hf0 : ∀ p, 0 ≤ f p := by
    intro p
    have hc0 : 0 ≤ c := by linarith
    unfold f mult
    apply mul_nonneg (factor_pos _ p).le
    split_ifs
    · exact hc0
    · norm_num
  have hmult : Multipliable mult := multipliable_of_ne_finset_one (s := {2})
    (fun p hp => if_neg (by simpa using hp))
  have hm : ∏' p : ℕ, mult p = c := by simp [mult]
  have hprod : (∏' p : ℕ, f p) = (∏' p : ℕ, factor (fun _ => none) p) * c := by
    rw [show (∏' p : ℕ, f p) = ∏' p : ℕ, factor (fun _ => none) p * mult p by rfl,
      (factor_multipliable _).tprod_mul hmult, hm]
  have hA := tprod_mono_bounded hf0 hcmp (factor_le_one _)
  rw [hprod] at hA
  have hA' : B*c ≤ A := by
    unfold B A a
    linarith
  have hh : B*((11:ℝ)/10) < A := (mul_lt_mul_of_pos_left hc B_pos).trans_le hA'
  simpa [mul_comm] using hh

end LS
