import Jordan.Law

namespace Jordan
noncomputable section
open Finset
variable {X : Type}

def tilt (μ : Law X) (r : X → ℚ) (hr : ∀ x, 0 ≤ r x) (hu : μ.ev r = 1) : Law X where
  ev f := μ.ev fun x => r x * f x
  mono h := μ.mono fun x => mul_le_mul_of_nonneg_left (h x) (hr x)
  const c := by rw [μ.mul, hu, one_mul]
  add f g := by simp only [mul_add, μ.add]
  scale c f := by simp only [mul_left_comm (r _) c, μ.scale]

private lemma coefficients (a : ℚ) (_ha : 0 ≤ a) (_ha' : a ≤ 1) :
    ∃ c d : ℚ, 0 ≤ c ∧ c ≤ 4/3 ∧ 0 ≤ d ∧ d ≤ 4/3 ∧
      c*a + d*(1-a) = 1 ∧ c*a = (4/3) * loss (1/4) a := by
  unfold loss
  by_cases h : a < 1/4
  · have hh : 0 < 1-a := by linarith
    rw [max_eq_right (by linarith : a-1/4 ≤ 0)]
    refine ⟨0, 1/(1-a), le_rfl, by norm_num, div_nonneg (by norm_num) hh.le, ?_, ?_, by ring⟩
    · rw [div_le_iff₀ hh]; linarith
    · rw [div_mul_cancel₀ _ hh.ne']; ring
  · have hh : 0 < a := by linarith
    rw [max_eq_left (by linarith : 0 ≤ a-1/4)]
    refine ⟨(4/3)*(a-1/4)/a, 4/3, div_nonneg (by linarith) hh.le, ?_, by norm_num,
      le_rfl, ?_, div_mul_cancel₀ _ hh.ne'⟩
    · rw [div_le_iff₀ hh]; linarith
    · rw [div_mul_cancel₀ _ hh.ne']; ring

/-- Redistribute the mass on a single fiber, preserving its total. -/
lemma distort (μ : Law X) (B : X → Prop) :
    ∃ ν : Law X, ν.ev (fun x => hit (B x)) =
        (4/3) * loss (1/4) (μ.ev fun x => hit (B x)) ∧
      ∀ A : X → Prop, ν.ev (fun x => hit (A x)) ≤ 4/3 * μ.ev (fun x => hit (A x)) := by
  let a := μ.ev fun x => hit (B x)
  obtain ⟨c,d,c0,c1,d0,d1,hu,hb⟩ := coefficients a (μ.nonneg fun x => hit_nn (B x))
    ((μ.mono fun x => hit_le (B x)).trans_eq (μ.const 1))
  let r := fun x => c * hit (B x) + d * (1 - hit (B x))
  have hr (x) : 0 ≤ r x ∧ r x ≤ 4/3 := by
    by_cases h : B x
    · simpa [r,h] using And.intro c0 c1
    · simpa [r,h] using And.intro d0 d1
  have he : μ.ev r = 1 := by
    unfold r
    rw [μ.add, μ.scale, μ.scale, μ.sub, μ.const]
    exact hu
  refine ⟨tilt μ r (fun x => (hr x).1) he, ?_, ?_⟩
  · change μ.ev (fun x => r x * hit (B x)) = _
    have he' (x) : r x * hit (B x) = c * hit (B x) := by
      by_cases h : B x <;> simp [h,r]
    simp only [he', μ.scale]
    exact hb
  · intro A
    rw [← μ.scale]
    exact μ.mono fun x => mul_le_mul_of_nonneg_right (hr x).2 (hit_nn _)

end
end Jordan
