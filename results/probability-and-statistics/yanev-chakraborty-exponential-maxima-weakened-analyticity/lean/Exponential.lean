import Raw
open MeasureTheory Set Filter
open scoped Interval
noncomputable section
namespace Maxima

def expo (p a : ℝ) (x : ℝ) : ℝ := p * Real.exp (a*x)

theorem expo_cont (p a : ℝ) : Continuous (expo p a) := by unfold expo; fun_prop

theorem expo_pos {p : ℝ} (hp : 0 < p) (a x : ℝ) : 0 < expo p a x := by
  unfold expo; positivity

theorem H_deriv {f : ℝ → ℝ} (hf : Continuous f) (z : ℝ) :
    HasDerivAt (H f) (f z) z :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem H_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (H f) :=
  continuous_iff_continuousAt.mpr (fun z => (H_deriv hf z).continuousAt)

theorem H_exp_shift (p a z v : ℝ) :
    H (expo p a) z - H (expo p a) v =
      Real.exp (a*v)*H (expo p a) (z-v) := by
  have hc := expo_cont p a
  have h := intervalIntegral.integral_add_adjacent_intervals
      (μ:=volume) (hc.intervalIntegrable 0 v) (hc.intervalIntegrable v z)
  have he := intervalIntegral.integral_comp_add_right (expo p a) (a:=0) (b:=z-v) v
  rw [zero_add,sub_add_cancel] at he
  have hfun : (fun x => expo p a (x+v)) = (fun x => Real.exp (a*v)*expo p a x) := by
    ext x; unfold expo; rw [mul_add,Real.exp_add]; ring
  rw [hfun,intervalIntegral.integral_const_mul] at he
  unfold H
  linarith

theorem expo_mul (p a v : ℝ) (n : ℕ) :
    expo p a (((n+1:ℕ):ℝ)*v) =
      expo p a v * (Real.exp (a*v))^n := by
  unfold expo
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 1; push_cast; ring

theorem expo_raw (m : ℕ) (r : ℕ) (p a : ℝ) : RawId m r (expo p a) := by
  intro z hz
  let g := expo p a
  have hg := expo_cont p a
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    let d := m+r+1
    let P := fun v : ℝ => -((H g z-H g v)^d)
    have hder (v : ℝ) :
        HasDerivAt P ((d:ℝ)*g v*(H g z-H g v)^(d-1)) v := by
      have hh := (((H_deriv hg v).const_sub (H g z)).pow d).neg
      change HasDerivAt (fun v => -((H g z-H g v)^d)) _ v
      convert hh using 1 <;> try rfl
      all_goals ring
    have hc : Continuous (fun v => (d:ℝ)*g v*(H g z-H g v)^(d-1)) :=
      (continuous_const.mul hg).mul ((continuous_const.sub (H_cont hg)).pow _)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hder v)
      (hc.intervalIntegrable 0 z)
    change raw m g (r+1) z = (H g z)^d
    rw [raw]
    calc
      _ = ∫ v in (0:ℝ)..z, (d:ℝ)*g v*(H g z-H g v)^(d-1) := by
        apply intervalIntegral.integral_congr
        intro v hv
        have hv' : v ∈ Icc 0 z := by simpa [uIcc_of_le hz] using hv
        dsimp only
        rw [ih _ (sub_nonneg.mpr hv'.2)]
        change (d:ℝ)*g ((d:ℝ)*v)*(H g (z-v))^(m+r) = _
        rw [show d-1=m+r by omega, H_exp_shift p a z v, mul_pow]
        rw [show g ((d:ℝ)*v) = g v * (Real.exp (a*v))^(m+r) from expo_mul p a v (m+r)]
        ring
      _ = _ := by
        rw [he]
        have hd : d≠0 := by omega
        simp [P,H,zero_pow hd]

theorem expo_id (m r : ℕ) (hm : 1 ≤ m) (p a A : ℝ) :
    IdAt m r (expo p a) A := raw_to_id hm (expo_raw m r p a) A

end Maxima
