import RadialEndpoint
open MeasureTheory
namespace Haddad
lemma weak_test_detects {n : ℕ} {p : ℝ} {g : V n → V n} (i : Fin n)
    (hi : ∀ x, g x i = radialBump x) :
    ¬ Sobolev p (fun _ => 0) g := by
  intro hs
  have ht := hs.weak radialBump bump_smooth bump_compact i
  have hc : Continuous (fun x : V n => radialBump x * radialBump x) :=
    bump_smooth.continuous.mul bump_smooth.continuous
  have hcompact : HasCompactSupport (fun x : V n => radialBump x * radialBump x) :=
    (bump_compact (n := n)).mul_right (f' := radialBump)
  have hpos := (integral_pos_iff_support_of_nonneg (μ := volume)
    (f := fun x : V n => radialBump x * radialBump x)
    (fun x => mul_self_nonneg _) (hc.integrable_of_hasCompactSupport hcompact)).mpr
    ((isOpen_ne_fun hc continuous_const).measure_pos volume ⟨0, by simp [radialBump, Real.smoothTransition.one]⟩)
  simp only [hi,zero_mul,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at ht
  exact hpos.ne' ht
end Haddad
