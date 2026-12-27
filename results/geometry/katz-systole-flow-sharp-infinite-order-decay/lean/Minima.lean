module

public import Lift

@[expose] public section

/-! Exact equality, including all zero-angle coordinates. -/
noncomputable section
open Set Real intervalIntegral
namespace Katz
variable {m d : ℕ} {G : Model m d}

/-- Squared homotopy systole in the lifted energy formulation. -/
def least (F : Lift G → ℝ) := ⨅ c, F c

lemma pole_energy (G : Model m d) : (pole G).E = 1 := by
  simp [Lift.E, Lift.H, Lift.V, Lift.h, Lift.vert, Lift.u, pole]

theorem initial_minimum (G : Model m d) : least (G := G) Lift.E = 1 := by
  have h : BddBelow (range (Lift.E (G := G))) :=
    ⟨1, by rintro _ ⟨c,rfl⟩; exact c.unit⟩
  exact le_antisymm ((ciInf_le h (pole G)).trans_eq (pole_energy G)) (le_ciInf Lift.unit)

lemma zero_integral {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ s, 0 ≤ f s)
    (h : (∫ s in (0 : ℝ)..1, f s) = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : f s = 0 := by
  by_contra he
  exact (integral_pos zero_lt_one hc.continuousOn (fun x _ ↦ hn x)
    ⟨s, hs, lt_of_le_of_ne (hn s) (Ne.symm he)⟩).ne' h

lemma primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f v : ℝ → E} {a : E} (hd : ∀ s, HasDerivAt f (v s) s) (hv : Continuous v)
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, v s = a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    f s = f 0 + s • a := by
  have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s) (fun x _ ↦ hd x)
    (hv.intervalIntegrable _ _)
  have e : (∫ x in (0 : ℝ)..s, v x) = ∫ _ in (0 : ℝ)..s, a := by
    apply integral_congr
    rw [uIcc_of_le hs.1]
    exact fun x hx ↦ ht x ⟨hx.1, hx.2.trans hs.2⟩
  rw [e, integral_const, sub_zero] at h
  exact (sub_eq_iff_eq_add'.mp h.symm)

namespace Lift
variable (c : Lift G)

/-- Winding once, no horizontal motion, no component in a rotating plane and
unit signed vertical velocity. -/
def Vertical : Prop :=
  (c.k = 1 ∨ c.k = -1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ j, c.dz j s = 0) ∧ (∀ j, c.dw j s = 0) ∧
    (∀ j, G.θ j ≠ 0 → c.z j s = 0) ∧ c.v s = c.k

lemma vertical_of_min (e : c.E = 1) : c.Vertical := by
  have hk : c.k = 1 ∨ c.k = -1 := by
    by_contra hk
    unfold E at e
    linarith [c.multi hk, c.H_nonneg]
  have hz : c.H = 0 := by
    have h := c.deficit
    rw [e, sub_self, zero_mul] at h
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  have hV : c.V = 1 := by simpa [E, hz] using e
  have hq : c.q = 0 := le_antisymm ((c.horizontal hk).trans_eq hz) c.q_nonneg
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, c.u s = 0 :=
    fun _ hs ↦ zero_integral c.uc c.u_nonneg hq hs
  have hv : (∫ s in (0 : ℝ)..1, (c.v s)^2) = 1 := by
    refine Eq.trans (integral_congr ?_) hV
    rw [uIcc_of_le zero_le_one]
    exact fun s hs ↦ by simp [vert, hu s hs]
  have hw : (∫ s in (0 : ℝ)..1, c.v s) = c.k := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ c.τder s) (c.vc.intervalIntegrable _ _),
      c.winding, add_sub_cancel_left]
  have hd : (∫ s in (0 : ℝ)..1, (c.v s - c.k)^2) = 0 := by
    simp_rw [sub_sq, mul_assoc (2 : ℝ), mul_comm (c.v _) (c.k : ℝ), ← mul_assoc (2 : ℝ)]
    rw [integral_add (by exact (show Continuous (fun s ↦ c.v s ^ 2 - 2 * c.k * c.v s) by
          fun_prop).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_sub (f := fun s ↦ c.v s ^ 2) (g := fun s ↦ 2 * c.k * c.v s)
        ((c.vc.pow 2).intervalIntegrable _ _) ((continuous_const.mul c.vc).intervalIntegrable _ _),
      integral_const_mul, hv, hw, integral_const]
    rcases hk with hk | hk <;> norm_num [hk]
  refine ⟨hk, fun s hs ↦ ?_⟩
  have h : c.h s = 0 := zero_integral c.hc c.h_nonneg hz hs
  unfold Lift.h at h
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp h₁ j (Finset.mem_univ _)))
  · exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp h₂ j (Finset.mem_univ _))
  · have t := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun j ↦ G.θ j ^ 2 * ‖c.z j s‖ ^ 2) (by intros; positivity)).mp (hu s hs) j
      (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left (pow_ne_zero _ hj)))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (zero_integral (f := fun s ↦ (c.v s - c.k)^2) (by fun_prop) (fun _ ↦ sq_nonneg _) hd hs))

theorem min_iff : c.E = 1 ↔ c.Vertical := by
  refine ⟨c.vertical_of_min, ?_⟩
  rintro ⟨hk,ht⟩
  have hh : c.H = 0 := by
    unfold H
    convert integral_congr (a := (0 : ℝ)) (b := 1) (f := c.h) (g := fun _ ↦ 0)
      (μ := MeasureTheory.volume) ?_ using 1
    · simp
    rw [uIcc_of_le zero_le_one]
    intro s hs
    simp [h, (ht s hs).1, (ht s hs).2.1]
  have hv : c.V = 1 := by
    unfold V
    convert integral_congr (a := (0 : ℝ)) (b := 1) (f := c.vert) (g := fun _ ↦ 1)
      (μ := MeasureTheory.volume) ?_ using 1
    · simp
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hu : c.u s = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : G.θ j = 0
      · simp [hj]
      · simp [(ht s hs).2.2.1 j hj]
    rcases hk with hk | hk <;> simp [vert, hu, (ht s hs).2.2.2, hk]
  simp [E, hh, hv]

theorem coordinates (e : c.E = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ j, c.z j s = c.z j 0) ∧ (∀ j, c.w j s = c.w j 0) ∧
    c.τ s = c.τ 0 + s * c.k := by
  have ht := (c.vertical_of_min e).2
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · simpa using primitive (c.zder j) (c.dzc j) (fun x hx ↦ (ht x hx).1 j) hs
  · simpa using primitive (c.wder j) (c.dwc j) (fun x hx ↦ (ht x hx).2.1 j) hs
  · exact primitive c.τder c.vc (fun x hx ↦ (ht x hx).2.2.2) hs

end Lift
end Katz
