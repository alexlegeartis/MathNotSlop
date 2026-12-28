import Steel.Criteria

/-! A perturbation of the output probabilities on six ordered alignments. -/

noncomputable section
namespace Steel
open Steel.Tree Filter Topology
open scoped Classical

abbrev Rule (n : ℕ) := Sample n → Tree → ℝ

variable {n : ℕ}

def Wins (f : Criterion n) (x : Sample n) (t : Tree) := ∀ u, f x u ≤ f x t

/-- At each ordered sample the output masses sum to one, are positive at
every maximizer and vanish elsewhere. -/
def FullSupport (f : Criterion n) (r : Rule n) : Prop :=
  ∀ x, (∑ t, r x t) = 1 ∧ ∀ t,
    (Wins f x t → 0 < r x t) ∧ (¬ Wins f x t → r x t = 0)

def uniform (f : Criterion n) : Rule n := fun x t =>
  if Wins f x t then 1 / ((Finset.univ.filter (Wins f x)).card : ℝ) else 0

theorem uniform_full (f : Criterion n) : FullSupport f (uniform f) := by
  intro x
  obtain ⟨m, hm, hmax⟩ := Finset.univ.exists_max_image (f x) Finset.univ_nonempty
  have h : 0 < ((Finset.univ.filter (Wins f x)).card : ℝ) := by
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨m, Finset.mem_filter.mpr ⟨hm, fun t => hmax t (Finset.mem_univ t)⟩⟩)
  unfold uniform
  constructor
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ h.ne']
  · intro t
    exact ⟨fun ht => by rw [if_pos ht]; exact one_div_pos.mpr h, fun ht => if_neg ht⟩

/-- Probability of returning the true labelled topology. -/
def success (r : Rule n) (t : Tree) (p : Edges) :=
  ∑ x, likelihood t p x * r x t

def Dominates (r' r : Rule n) : Prop :=
  (∀ t p, Legal p → success r t p ≤ success r' t p) ∧
  ∃ t p, Legal p ∧ success r t p < success r' t p

def Inadmissible (f : Criterion n) : Prop :=
  ∀ r, FullSupport f r → ∃ r', FullSupport f r' ∧ Dominates r' r

def point (u v : Site) (x : Sample n) : ℝ :=
  if x = (u, v, fun _ => D) then 1 else 0

def block (u v : Site) (x : Sample n) := point u v x - point u D x - point D v x

def transfer (x : Sample n) := block X Y x - block Z W x

theorem off_test {x : Sample n} (hx : ¬ Test x) : transfer x = 0 := by
  have off (u v : Site) (h : Partners u v) : block u v x = 0 := by
    have zero (s r : Site) (hs : s = u ∨ s = D) (hr : r = v ∨ r = D) : point s r x = 0 := by
      apply if_neg
      rintro rfl
      exact hx ⟨u, v, h, hs, hr, rfl⟩
    rw [block, zero u v (.inl rfl) (.inl rfl), zero u D (.inl rfl) (.inr rfl),
      zero D v (.inr rfl) (.inl rfl), sub_zero, sub_zero]
  rw [transfer, off X Y (.inl ⟨rfl, rfl⟩), off Z W (.inr ⟨rfl, rfl⟩), sub_zero]

theorem expectation (t : Tree) (p : Edges) :
    ∑ x : Sample n, likelihood t p x * transfer x =
      contrast t p * prob t p D ^ n := by
  have ev (u v : Site) :
      ∑ x : Sample n, likelihood t p x * point u v x =
        prob t p u * prob t p v * prob t p D ^ n := by
    rw [Finset.sum_eq_single (u, v, fun _ => D)]
    · simp [point, likelihood]
    · intro x _ h
      simp [point, h]
    · simp
  simp only [transfer, block, mul_sub, Finset.sum_sub_distrib, ev]
  unfold contrast
  ring

def direction : Tree → ℝ
  | A => 1
  | B => -1
  | C => 0

def shift (r : Rule n) (ε : ℝ) : Rule n :=
  fun x t => r x t + ε * transfer x * direction t

/-- Finiteness gives a single positive step size even for order-dependent rules. -/
theorem safe_shift {f : Criterion n} (hf : Ties f) {r : Rule n} (hr : FullSupport f r) :
    ∃ ε > 0, FullSupport f (shift r ε) := by
  have safe : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x t, Wins f x t → 0 < shift r ε x t := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun t => ?_
    by_cases hw : Wins f x t
    · have hc : ContinuousAt (fun ε => shift r ε x t) 0 := by unfold shift; fun_prop
      have h := continuousAt_const.eventually_lt hc
        (show 0 < shift r 0 x t by simpa [shift] using ((hr x).2 t).1 hw)
      exact h.mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h => (hw h).elim
  obtain ⟨ε, hε, hs⟩ := (eventually_mem_nhdsWithin.and
    (safe.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  refine ⟨ε, hε, fun x => ⟨?_, fun t => ⟨hs x t, fun hw => ?_⟩⟩⟩
  · have hd : ∑ t, direction t = 0 := by
      change ∑ t ∈ ({A, B, C} : Finset Tree), direction t = 0
      simp [direction]
    unfold shift
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd, (hr x).1, mul_zero, add_zero]
  · have hx : ¬ Test x := fun h => hw fun u => (hf x h u t).le
    simp [shift, off_test hx, ((hr x).2 t).2 hw]

theorem gain (r : Rule n) (ε : ℝ) (t : Tree) (p : Edges) :
    success (shift r ε) t p = success r t p +
      ε * (contrast t p * prob t p D ^ n) * direction t := by
  rw [← expectation]
  unfold success shift
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem improves (r : Rule n) {ε : ℝ} (hε : 0 < ε) {p : Edges} (hp : Legal p) :
    success r A p < success (shift r ε) A p ∧
    success r B p < success (shift r ε) B p ∧
    success r C p = success (shift r ε) C p := by
  obtain ⟨ha, hb⟩ := contrast_sign hp
  simp only [gain, direction, mul_one, mul_neg, mul_zero, add_zero, lt_add_iff_pos_right,
    neg_pos, and_true]
  exact ⟨mul_pos hε (mul_pos ha (pow_pos (prob_pos A hp D) n)),
    mul_neg_of_pos_of_neg hε (mul_neg_of_neg_of_pos hb (pow_pos (prob_pos B hp D) n))⟩

theorem inadmissible_of_ties {f : Criterion n} (hf : Ties f) : Inadmissible f := by
  intro r hr
  obtain ⟨ε, hε, hs⟩ := safe_shift hf hr
  refine ⟨shift r ε, hs, ?_, A, _, half_legal, (improves r hε half_legal).1⟩
  intro t p hp
  obtain ⟨ha, hb, hc⟩ := improves r hε hp
  cases t
  · exact ha.le
  · exact hb.le
  · exact hc.le

end Steel
