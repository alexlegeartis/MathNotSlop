import ABT.Constant

/-! The implication from the cited limit, kept separate from its proof. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

def ratio (a : ℕ → Ω → Cycles) (n : ℕ) := distance a n / Real.log n

/-- Theorem 5.1 in the limit form on page 4, with the same common uniforms and Q. -/
def ABT51 : Prop := Tendsto (ratio (scheme false)) atTop (𝓝 qbar)

/-- Only the one-sided consequence of Theorem 5.1 is needed. -/
def NaturalUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ratio (scheme false) n ≤ qbar + ε

theorem improvement_of_upper (hu : NaturalUpper) :
    limsup (ratio (scheme true)) atTop ≤ qbar - δ ∧
    liminf (ratio (scheme true)) atTop < qbar := by
  have low : IsBoundedUnder (· ≥ ·) atTop (ratio (scheme true)) := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [ratio,distance_eq]
    exact div_nonneg (value_nn ..) (Real.log_nonneg (by exact_mod_cast hn))
  have up (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, ratio (scheme true) n ≤ qbar - δ + ε := by
    filter_upwards [hu ε hε, log_gain, eventually_gt_atTop (1:ℕ)] with n h hg hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [ratio,distance_eq,div_le_iff₀ hl] at h ⊢
    linarith
  have lim : limsup (ratio (scheme true)) atTop ≤ qbar - δ :=
    le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le low.isCoboundedUnder_le (up ε hε)
  refine ⟨lim,?_⟩
  have hl := liminf_le_limsup (isBoundedUnder_of_eventually_le (up 1 one_pos)) low
  linarith [δ_pos]

theorem improvement_of_ABT51 (h : ABT51) :
    limsup (ratio (scheme true)) atTop ≤ qbar - δ ∧
    liminf (ratio (scheme true)) atTop < qbar := by
  apply improvement_of_upper
  intro ε hε
  exact ((tendsto_order.mp h).2 _ (lt_add_of_pos_right qbar hε)).mono fun _ hx ↦ hx.le

end ABT
