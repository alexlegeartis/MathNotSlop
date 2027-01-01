import Raw
open MeasureTheory Set Filter
namespace Maxima

theorem unscale {f g : ℝ → ℝ} {d b : ℝ} (hd : 0 < d)
    (h : LocalAE (fun x => f (d*x)) (fun x => g (d*x)) b) :
    LocalAE f g (d*b) := by
  have hp := pull (f := fun x => f (d*x)) (g := fun x => g (d*x))
    (inv_pos.mpr hd) (b := d*b) (a := b) (by rw [inv_mul_cancel_left₀ hd.ne']) h
  simpa only [LocalAE,mul_inv_cancel_left₀ hd.ne'] using hp

theorem globalize {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (hc : 1 < c)
    (start : LocalAE f g a) (step : ∀ b, 0 < b → LocalAE f g b → LocalAE f g (c*b)) :
    f =ᵐ[volume.restrict (Ici (0:ℝ))] g := by
  have cp : 0 < c := by linarith
  have aux (n : ℕ) : LocalAE f g (c^n*a) := by
    induction n with
    | zero => simpa using start
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact step _ (by positivity) ih
  have alln : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℕ,
      x ∈ Icc 0 (c^n*a) → f x = g x :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Icc).mp (aux n)
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  filter_upwards [alln] with x hx hx0
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x/a) hc
  exact hx n ⟨hx0, ((div_lt_iff₀ ha).mp hn).le⟩
end Maxima
