import BarNatan.Exchange

/-! The two extra symmetries in the perturbative hint select the same solution. -/
noncomputable section
open Real
namespace BarNatan

lemma A_neg (x y : ℝ) : A (-x) (-y) = exp y * A x y := by
  unfold A
  rw [← neg_add, B_neg, B_neg, neg_add, exp_add, exp_neg y]
  have := exp_ne_zero (-x)
  have := exp_ne_zero y
  field_simp

lemma C_neg_swap (z : Plane) : C (-z) = C z.swap := by
  suffices (fun w => C (-w)) = (fun w => C w.swap) from congrFun this z
  refine dense_ext elementary_solution.dense (analytic_C.cont.comp continuous_neg)
    analytic_C.flip.cont ?_
  intro w hw
  change Regular _ _ w at hw
  apply mul_left_cancel₀ (mul_ne_zero hw.1 hw.2.1)
  have h := balance w.2 w.1
  rw [add_comm w.2 w.1] at h
  have he : exp (-w.2) * exp w.2 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hb : w.2 * A w.2 w.1 + w.1 * (exp w.2 * A w.1 w.2) = w.1+w.2 := by
    linear_combination -exp w.2 * h + (w.1+w.2-w.2*A w.2 w.1)*he
  have h₁ : -w.2 * C (-w) = A (-w.1) (-w.2) - 1 := mul_C (-w)
  have h₂ : w.1 * C w.swap = A w.2 w.1 - 1 := mul_C w.swap
  rw [A_neg] at h₁
  linear_combination -w.1 * h₁ - w.2 * h₂ - hb

lemma selected_neg (z : Plane) : selected (-z) = selected z.swap := by
  have ht : t (-z) = t z.swap := by
    change (-z.1 - -z.2) / 2 = (z.2 - z.1) / 2
    ring
  symm
  apply eq_selected
  have hs : (-z).swap = -z.swap := rfl
  rw [G, C_neg_swap, hs, C_neg_swap, ht]
  exact selected_eq z.swap

lemma Solution.neg_swap {a b : Fn} (h : Solution a b)
    (hw : ∀ w, weight a b (-w) = weight a b w.swap) (z : Plane) :
    a (-z) = -b z.swap ∧ b (-z) = -a z.swap := by
  have hd (w : Plane) : a (-w) - b (-w) = a w.swap - b w.swap := by
    rw [h.difference, h.difference, hw, C_neg_swap]
  have ha : (fun w => a (-w)) = (fun w => -b w.swap) := by
    refine dense_ext dense_s (h.left.cont.comp continuous_neg) h.right.flip.cont.neg ?_
    intro w hs
    apply mul_left_cancel₀ (show s w ≠ 0 from hs)
    have hh : -w.1 * a (-w) + -w.2 * b (-w) =
        w.2 * a w.swap + w.1 * b w.swap := hw w
    unfold s
    linear_combination -hh + w.2 * hd w
  have hc : a (-z) = -b z.swap := congrFun ha z
  exact ⟨hc, by linarith [hd z]⟩

theorem Solution.parity {a b : Fn} (h : Solution a b) (he : Exchange a b) (z : Plane) :
    a (-z) + a z = -1/2 ∧ b (-z) + b z = 1/2 := by
  have hr : ∀ z, weight a b z = selected z :=
    fun w => eq_selected ((h.exchange_iff.mp he) w)
  have hw (w : Plane) : weight a b (-w) = weight a b w.swap := by
    rw [hr, hr, selected_neg]
  obtain ⟨ha, hb⟩ := h.neg_swap hw z
  rw [ha, hb, he z]
  have hh : b z.swap = 1/2 + a z := he z.swap
  constructor <;> linarith

/-- Global oddness about the given constants also suffices to force exchange. -/
theorem Solution.exchange_iff_parity {a b : Fn} (h : Solution a b) :
    Exchange a b ↔ ∀ z, a (-z) + a z = -1/2 ∧ b (-z) + b z = 1/2 := by
  refine ⟨h.parity, fun hp z => ?_⟩
  have hw (w : Plane) : weight a b (-w) = weight a b w.swap := by
    rw [(h.reduced w).2]
    simp only [weight, Prod.fst_neg, Prod.snd_neg, t]
    linear_combination -w.1 * (hp w).1 - w.2 * (hp w).2
  linarith [(h.neg_swap hw z).2, (hp z).2]

lemma Solution.initial_of_exchange {a b : Fn} (h : Solution a b) (he : Exchange a b) :
    Initial a b := by
  obtain ⟨h₁,h₂⟩ := h.parity he (0,0)
  have hn : -((0,0) : Plane) = (0,0) := neg_zero
  rw [hn] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

end BarNatan
