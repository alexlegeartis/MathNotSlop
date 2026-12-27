import BarNatan.Selected

/-! What imposing the additional exchange symmetry achieves. -/
noncomputable section
namespace BarNatan

lemma Solution.difference {a b : Fn} (h : Solution a b) (z : Plane) :
    a z - b z = C z * P (weight a b z) := by
  obtain ⟨ha,hb⟩ := family_parameter h
  have hd := family_diff (parameter a b) z
  rw [← ha, ← hb, weight_parameter h.reduced] at hd
  rw [hd, P]
  ring

lemma Solution.scalar {a b : Fn} (h : Solution a b) (z : Plane) :
    G z (weight a b z) = -(a z - b z) - (a z.swap - b z.swap) := by
  rw [G, h.difference, h.difference z.swap, (h.reduced z).2]
  ring

theorem Solution.exchange_iff {a b : Fn} (h : Solution a b) :
    Exchange a b ↔ ∀ z, G z (weight a b z) = 1 := by
  constructor
  · intro he z
    rw [h.scalar, he z, he z.swap, Prod.swap_swap]
    ring
  · intro he
    suffices b = (fun z => 1/2 + a z.swap) from congrFun this
    refine dense_ext dense_s h.right.cont (continuous_const.add h.left.flip.cont) ?_
    intro z hz
    apply mul_left_cancel₀ (show s z ≠ 0 from hz)
    have hd := (h.scalar z).symm.trans (he z)
    have hw := (h.reduced z).2
    simp only [weight, Prod.fst_swap, Prod.snd_swap, t] at hw
    unfold s
    linear_combination z.1 * hd - hw

lemma selected_flip (z : Plane) : selected z.swap = selected z + t z := by
  symm
  apply eq_selected
  rw [G, Prod.swap_swap, t_swap, add_neg_cancel_right, add_comm]
  exact selected_eq z

/-- On the antidiagonal the transpose condition itself gives the scalar equation. -/
lemma selected_boundary (x : ℝ) : selected (x,-x) = -L x := by
  have ht : t (x,-x) = x := by unfold t; dsimp; ring
  have hw : weight (f12 0) (f21 0) (x,-x) = -L x := by
    rw [weight_family, U, ht]; simp [s]
  rw [← hw]
  symm
  apply eq_selected
  by_cases hx : x = 0
  · simp [hx, weight, G, P, t]
    norm_num
  rw [elementary_solution.scalar]
  apply mul_left_cancel₀ hx
  have h := (elementary_solution.reduced (x,-x)).2
  rw [ht] at h
  unfold weight at h
  dsimp only [Prod.fst_swap, Prod.snd_swap] at h
  linear_combination h

def selectedK : Fn := divS (fun z => selected z + L (t z))

lemma analytic_selectedK : Analytic selectedK :=
  analytic_divS fun z => (analytic_selected z).fun_add ((analytic_L _).comp (analytic_t z))

lemma U_selected (z : Plane) : U selectedK z = selected z := by
  have ht : t (z.1, -z.1) = z.1 := by unfold t; dsimp; ring
  rw [U, selectedK, s, mul_divS, selected_boundary, ht]
  ring

lemma symmetric_selectedK : Symmetric selectedK := by
  apply symmetric_of_U analytic_selectedK
  intro z
  rw [U_selected, U_selected, selected_flip]

theorem selected_solution :
    Solution (f12 selectedK) (f21 selectedK) ∧ Exchange (f12 selectedK) (f21 selectedK) := by
  have h := family_solution analytic_selectedK symmetric_selectedK
  refine ⟨h, h.exchange_iff.mpr fun z => ?_⟩
  rw [weight_family, U_selected, selected_eq]

/-- Existence and uniqueness under exchange. The root is specified implicitly. -/
theorem unique_exchange : ∃! p : Fn × Fn, Solution p.1 p.2 ∧ Exchange p.1 p.2 := by
  refine ⟨(f12 selectedK, f21 selectedK), selected_solution, ?_⟩
  rintro ⟨a,b⟩ ⟨ha,he⟩
  have hw : ∀ z, weight a b z = weight (f12 selectedK) (f21 selectedK) z := by
    intro z
    rw [weight_family, U_selected]
    exact eq_selected ((ha.exchange_iff.mp he) z)
  obtain ⟨h₁,h₂⟩ := ha.ext_weight selected_solution.1 hw
  exact Prod.ext h₁ h₂

end BarNatan
