import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! From finite weighted plots to the limit in Presutti–Stromquist (1)–(3). -/

open Finset Filter Topology
noncomputable section
namespace PS

variable {ι κ X Y : Type} [LinearOrder X] [LinearOrder Y]

def hit (x : ι → X) (y : ι → Y) (a b c d : ι) : ℝ :=
  if x a < x b ∧ x b < x c ∧ x c < x d ∧ y c < y a ∧ y a < y d ∧ y d < y b
    then 1 else 0

def score [Fintype ι] (w : ι → ℝ) (x : ι → X) (y : ι → Y) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, w a * w b * w c * w d * hit x y a b c d

/-- Count increasing index quadruples with the third value smallest and the second largest. -/
def copies {n : ℕ} (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, hit id π a b c d

def density {n : ℕ} (π : Equiv.Perm (Fin n)) := copies π / n.choose 4

def best (n : ℕ) := univ.sup' univ_nonempty (@density n)

def raw (n : ℕ) := univ.sup' univ_nonempty (fun π : Equiv.Perm (Fin n) => copies π / (n : ℝ)^4)

def bound := sSup (Set.range raw)

def packing := 24 * bound

lemma raw_le (n : ℕ) : raw n ≤ bound := by
  refine le_csSup (s := Set.range raw) ⟨1, ?_⟩ ⟨n, rfl⟩
  rintro _ ⟨m,rfl⟩
  unfold raw
  apply sup'_le
  intro π _
  apply div_le_of_le_mul₀ (by positivity) zero_le_one
  calc
    _ ≤ ∑ _a : Fin m, ∑ _b : Fin m, ∑ _c : Fin m, ∑ _d : Fin m, (1:ℝ) := by
      unfold copies
      gcongr
      unfold hit
      split <;> simp
    _ = _ := by simp; ring

lemma raw_nonneg (n : ℕ) : 0 ≤ raw n := by
  refine le_trans ?_ (le_sup' (fun π : Equiv.Perm (Fin n) => copies π / (n : ℝ)^4)
    (mem_univ (1 : Equiv.Perm (Fin n))))
  apply div_nonneg _ (by positivity)
  unfold copies
  iterate 4 apply sum_nonneg; intro _ _
  unfold hit
  split <;> simp

lemma bound_nonneg : 0 ≤ bound := (raw_nonneg 0).trans (raw_le 0)

private lemma rank {n : ℕ} (e : ι ↪ Fin n) (x : ι → X) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, x i < x j → σ (e i) < σ (e j) := by
  let f : Fin n → WithBot X := Function.extend e (fun i => ↑(x i)) (fun _ => ⊥)
  refine ⟨(Tuple.sort f).symm, fun i j h => lt_of_not_ge fun h' => ?_⟩
  have hh := Tuple.monotone_sort f h'
  simp only [Function.comp_apply, Equiv.apply_symm_apply, f, e.injective.extend_apply,
    WithBot.coe_le_coe] at hh
  exact h.not_ge hh

private lemma restrict_sum [Fintype ι] [Fintype κ] (e : ι ↪ κ) (f : ι → ℝ) (g : κ → ℝ)
    (hg : ∀ j, 0 ≤ g j) (h : ∀ i, f i ≤ g (e i)) : ∑ i, f i ≤ ∑ j, g j := by
  classical
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [← sum_image e.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hg j)

lemma plot_le [Fintype ι] (x : ι → X) (y : ι → Y) {n : ℕ} (h : Fintype.card ι ≤ n) :
    (∑ a, ∑ b, ∑ c, ∑ d, hit x y a b c d) ≤
      (raw n) * (n : ℝ)^4 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (β := Fin n) (show Fintype.card ι ≤ Fintype.card (Fin n) by simpa)
  obtain ⟨σ, hx⟩ := rank e x
  obtain ⟨τ, hy⟩ := rank e y
  let π := σ.symm.trans τ
  let j := e.trans σ.toEmbedding
  have hp (a b c d : Fin n) : 0 ≤ hit id π a b c d := by unfold hit; split <;> simp
  have hc : (∑ a, ∑ b, ∑ c, ∑ d, hit x y a b c d) ≤ copies π := by
    unfold copies
    iterate 4
      apply restrict_sum j
      · intros
        repeat' first | apply sum_nonneg; intro _ _ | apply hp
      intro
    rename_i a b c d
    unfold hit
    simp only [id_eq, j, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, π,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    split
    · next h => rw [if_pos ⟨hx _ _ h.1,hx _ _ h.2.1,hx _ _ h.2.2.1,
        hy _ _ h.2.2.2.1,hy _ _ h.2.2.2.2.1,hy _ _ h.2.2.2.2.2⟩]
    · split <;> simp
  refine hc.trans ?_
  by_cases hn : n = 0
  · subst n; simp [copies]
  exact (div_le_iff₀ (by positivity : 0 < (n : ℝ)^4)).mp
    (le_sup' (fun ρ : Equiv.Perm (Fin n) => copies ρ / (n : ℝ)^4) (mem_univ π))

variable [Fintype ι]

private lemma replicate_count (m : ι → ℕ) (x : ι → X) (y : ι → Y) :
    score (fun i => (m i : ℝ)) x y =
      ∑ a : (Σ i, Fin (m i)), ∑ b : (Σ i, Fin (m i)), ∑ c : (Σ i, Fin (m i)),
        ∑ d : (Σ i, Fin (m i)), hit (x ∘ Sigma.fst) (y ∘ Sigma.fst) a b c d := by
  have expand (f : ι → ℝ) :
      (∑ i, (m i : ℝ) * f i) = ∑ a : (Σ i, Fin (m i)), f a.1 := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    change (m i : ℝ) * f i = ∑ _ : Fin (m i), f i
    simp
  simp only [score, mul_assoc, ← mul_sum]
  rw [expand]
  iterate 3
    apply sum_congr rfl
    intro a _
    rw [expand]
  rfl

private lemma round_le (w : ι → ℝ) (x : ι → X) (y : ι → Y)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i ≤ 1) (n : ℕ) (hn : 0 < n) :
    score (fun i => (⌊w i * n⌋₊ : ℝ) / n) x y ≤ raw n := by
  let m (i : ι) := ⌊w i * n⌋₊
  have hc : Fintype.card (Σ i, Fin (m i)) ≤ n := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    have h : ∑ i, (m i : ℝ) ≤ n := calc
      _ ≤ ∑ i, w i * n := sum_le_sum (fun i _ => Nat.floor_le (mul_nonneg (hw i) (by positivity)))
      _ = (∑ i, w i) * n := (sum_mul ..).symm
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast h
  have h := plot_le (x ∘ Sigma.fst) (y ∘ Sigma.fst) hc
  rw [← replicate_count] at h
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^4)).mpr at h
  convert h using 1
  simp only [score, div_eq_mul_inv, sum_mul]
  iterate 4 apply sum_congr rfl; intro _ _
  dsimp [m]
  ring


private lemma eventually_raw (w : ι → ℝ) (x : ι → X) (y : ι → Y)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i ≤ 1) {r : ℝ} (hr : r < score w x y) :
    ∀ᶠ n in atTop, r < raw n := by
  let u (n : ℕ) (i : ι) := (⌊w i * n⌋₊ : ℝ) / n
  have hu (i : ι) : Tendsto (fun n => u n i) atTop (𝓝 (w i)) :=
    (tendsto_nat_floor_mul_div_atTop (hw i)).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n => score (u n) x y) atTop (𝓝 (score w x y)) := by
    unfold score
    iterate 4 apply tendsto_finset_sum; intro _ _
    exact ((((hu _).mul (hu _)).mul (hu _)).mul (hu _)).mul tendsto_const_nhds
  filter_upwards [hs.eventually (lt_mem_nhds hr), eventually_gt_atTop 0] with n h hn
  exact lt_of_lt_of_le h (round_le w x y hw hm n hn)

theorem score_le (w : ι → ℝ) (x : ι → X) (y : ι → Y)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i ≤ 1) : score w x y ≤ bound := by
  by_contra! h
  obtain ⟨n, hn⟩ := (eventually_raw w x y hw hm h).exists
  exact hn.not_ge (raw_le n)

lemma uniform {n : ℕ} (π : Equiv.Perm (Fin n)) :
    score (fun _ => 1 / (n:ℝ)) id π = copies π / (n:ℝ)^4 := by
  simp only [score, copies, div_eq_mul_inv, sum_mul]
  iterate 4 apply sum_congr rfl; intro _ _
  ring

lemma raw_max (n : ℕ) : ∃ π : Equiv.Perm (Fin n), raw n = copies π / (n:ℝ)^4 ∧
    best n = density π := by
  obtain ⟨π, hπ, hm⟩ := exists_max_image univ (@copies n) univ_nonempty
  refine ⟨π, le_antisymm ?_ (le_sup' (fun ρ => copies ρ / (n:ℝ)^4) hπ),
    le_antisymm ?_ (le_sup' density hπ)⟩ <;>
    apply sup'_le <;> intro ρ hρ <;> exact div_le_div_of_nonneg_right (hm ρ hρ) (by positivity)

theorem raw_limit : Tendsto raw atTop (𝓝 bound) := by
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => Eventually.of_forall fun n =>
    (raw_le n).trans_lt hr⟩
  obtain ⟨_, ⟨n,rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty raw) hr
  obtain ⟨π,hπ,-⟩ := raw_max n
  rw [hπ, ← uniform] at hn
  exact eventually_raw _ _ _ (by intros; positivity) (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases h : n = 0
    · simp [h]
    · rw [mul_one_div, div_self (by positivity)]) hn

theorem packing_limit : Tendsto best atTop (𝓝 packing) := by
  have ht (c : ℝ) : Tendsto (fun n : ℕ => 1 - c / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds (x := c) |>.div_atTop tendsto_natCast_atTop_atTop)
  have h := ((tendsto_const_nhds (x := (24:ℝ))).mul raw_limit).div
    (((ht 1).mul (ht 2)).mul (ht 3)) (by norm_num)
  simp only [one_mul, div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 4] with n hn
  obtain ⟨π,hπ,hb⟩ := raw_max n
  simp only [Pi.div_apply, hb, hπ, density]
  have hc : (n.choose 4 : ℝ) = ((n:ℝ)-3)*(n-2:ℝ)*(n-1:ℝ)*n/24 := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose n 4)
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 3 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)] at he
    linarith
  rw [hc]
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : (n:ℝ) ≠ 0 := by linarith
  have hs (k : ℝ) : 1 - k / n = ((n:ℝ)-k)/n := by field_simp
  simp only [hs]
  field_simp

end PS
