import Steel.Patterns

noncomputable section
namespace Steel

def change (i j : State) : ℕ := if i = j then 0 else 1

/-- Minimum number of changes over all assignments to the two internal vertices. -/
def cost (t : Tree) (s : Site) : ℕ :=
  let x := order t s
  Finset.univ.inf' Finset.univ_nonempty fun z : State × State =>
    change z.1 z.2 + change z.1 x.1 + change z.1 x.2.1 +
      change z.2 x.2.2.1 + change z.2 x.2.2.2

theorem costs (t : Tree) : cost t D = 3 ∧ cost t X = 2 ∧ cost t Y = 2 ∧
    cost t Z = 2 ∧ cost t W = 2 := by
  cases t <;> decide +kernel

variable {n : ℕ}

/-- The first two sites come from a complementary pair. Either may be
replaced by D. All remaining sites are D. -/
def Test (x : Sample n) : Prop :=
  ∃ u v, Partners u v ∧ (x.1 = u ∨ x.1 = D) ∧ (x.2.1 = v ∨ x.2.1 = D) ∧
    x.2.2 = fun _ => D

abbrev Criterion (n : ℕ) := Sample n → Tree → ℝ

def Ties (f : Criterion n) : Prop := ∀ x, Test x → ∀ t t', f x t = f x t'

/-- Both criteria are maximized, so negate the sum of minimum costs. -/
def parsimony (x : Sample n) (t : Tree) : ℝ :=
  -((cost t x.1 + cost t x.2.1 + ∑ i, cost t (x.2.2 i) : ℕ) : ℝ)

theorem parsimony_eq (x : Sample n) (t : Tree) :
    parsimony x t = -((∑ i, cost t (sites x i) : ℕ) : ℝ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [sites, parsimony, Fin.consEquiv_apply, add_assoc]

theorem mp_ties : Ties (parsimony (n := n)) := by
  rintro x ⟨u, v, h, hs, hr, hz⟩ t t'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hs with hs | hs <;> rcases hr with hr | hr <;>
    simp only [parsimony, hs, hr, hz, costs t, costs t']

theorem uniform_prob (t : Tree) (s : Site) : prob t (fun _ => 0) s = 1 / 256 := by
  norm_num [prob, step, State]

theorem continuous_prob (t : Tree) (s : Site) :
    Continuous fun r : ℝ => prob t (fun _ => r) s := by
  have h (i j : State) : Continuous fun r => step r i j := by
    unfold step
    split <;> fun_prop
  unfold prob
  dsimp only
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((((continuous_const.mul (h i j)).mul (h i _)).mul (h i _)).mul (h j _)).mul (h j _)

/-- Approach the independent fit by legal, common branch vectors. -/
theorem profile_lower (t : Tree) (x : Sample n) :
    (1 / 256 : ℝ) ^ (n + 2) ≤ profile x t := by
  have hc : Continuous fun r : ℝ => likelihood t (fun _ => r) x :=
    ((continuous_prob t _).mul (continuous_prob t _)).mul
      (continuous_finsetProd _ fun i _ => continuous_prob t _)
  have h (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      likelihood t (fun _ => r) x ≤ profile x t :=
    (profile_isLUB x t).1 ⟨_, fun _ => hr, rfl⟩
  have hzero : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hz := le_on_closure h hc.continuousOn continuousOn_const hzero
  simp only [likelihood, uniform_prob, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hz
  rw [pow_add, pow_two, mul_comm]
  exact hz

/-- AM–GM applied to dx and dy, with d(x + y) ≤ d(4 - 2d) ≤ 2. -/
theorem product_bound {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd1 : d ≤ 1) (h : 2 * d + x + y ≤ 4) (hn : 2 ≤ n) :
    x * y * d ^ n ≤ 1 := by
  have hsum : d * x + d * y ≤ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h hd, sq_nonneg (d - 1)]
  have h2 : x * y * d ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsum 2
    nlinarith only [hsq, sq_nonneg (d * x - d * y)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, ← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd hd1)).trans h2

theorem profile_test (hn : 2 ≤ n) (x : Sample n) (hx : Test x) (t : Tree) :
    profile x t = (1 / 256 : ℝ) ^ (n + 2) := by
  refine le_antisymm ((profile_isLUB x t).2 ?_) (profile_lower t x)
  rintro _ ⟨p, hp, rfl⟩
  change Legal p at hp
  obtain ⟨u, v, h, hs, hr, hz⟩ := hx
  obtain ⟨hu, hv, hsum⟩ := scaled_bound t hp h
  have hs' : scaled t p x.1 ≤ scaled t p u := by
    rcases hs with h' | h' <;> rw [h']
    exact hu
  have hr' : scaled t p x.2.1 ≤ scaled t p v := by
    rcases hr with h' | h' <;> rw [h']
    exact hv
  have pos (s : Site) : 0 ≤ scaled t p s :=
    (mul_pos (by norm_num) (prob_pos t hp s)).le
  have hprod := product_bound (pos D) (pos x.1) (pos x.2.1)
    (by linarith only [hu, hv, hsum]) (by linarith only [hs', hr', hsum]) hn
  change likelihood t p x ≤ _
  simp only [likelihood, hz, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 256 ^ (n + 2) by positivity)
  rw [← mul_pow (256 : ℝ) (1 / 256)]
  norm_num
  unfold scaled at hprod
  rw [mul_pow] at hprod
  rw [pow_add]
  refine le_trans (le_of_eq ?_) hprod
  ring

theorem ml_ties (hn : 2 ≤ n) : Ties (profile (n := n)) := by
  intro x hx t t'
  rw [profile_test hn x hx, profile_test hn x hx]

end Steel
