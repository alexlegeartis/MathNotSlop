import Core
import Mathlib.Tactic
open MeasureTheory Set
noncomputable section
namespace Maxima

def LocalEq (f g : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) A, f t = g t

theorem clip_mem {A : ℝ} (hA : 0 ≤ A) (t : ℝ) :
    max 0 (min A t) ∈ Icc (0:ℝ) A :=
  ⟨le_max_left _ _, max_le hA (min_le_left _ _)⟩

def clip (A : ℝ) (f : ℝ → ℝ) (t : ℝ) := f (max 0 (min A t))

theorem clip_cont {A : ℝ} {f : ℝ → ℝ} (hA : 0 ≤ A)
    (hf : ContinuousOn f (Icc 0 A)) :
    Continuous (clip A f) := by
  apply ContinuousOn.comp_continuous hf (continuous_const.max (continuous_const.min continuous_id))
  intro t; exact clip_mem hA t

theorem clip_eq {A : ℝ} (f : ℝ → ℝ) :
    LocalEq f (clip A f) A := by
  intro t ht; simp [clip, min_eq_right ht.2, max_eq_right ht.1]

theorem cube_congr {f g : ℝ → ℝ} {A z : ℝ} (m : ℕ)
    (hfg : LocalEq f g A) (hz : 0 ≤ z) (hza : z ≤ A) :
    cube m f z = cube m g z := by
  unfold cube
  congr 1
  apply avg_congr
  intro v hv
  apply hfg
  exact ⟨mul_nonneg hz hv.1, (mul_le_of_le_one_right hz hv.2).trans hza⟩

theorem new_arg {m r : ℕ} {A z v : ℝ} (hz : 0 ≤ z)
    (hb : ((m+r+1:ℕ):ℝ)*z ≤ A) (hv : v ∈ Icc (0:ℝ) 1) :
    (((m+r+1:ℕ):ℝ)*z*v) ∈ Icc (0:ℝ) A := by
  have hh : 0 ≤ ((m+r+1:ℕ):ℝ)*z := mul_nonneg (Nat.cast_nonneg _) hz
  exact ⟨mul_nonneg hh hv.1, (mul_le_of_le_one_right hh hv.2).trans hb⟩

theorem prev_arg {m r : ℕ} {A z v : ℝ} (hz : 0 ≤ z)
    (hb : ((m+r+1:ℕ):ℝ)*z ≤ A) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ z*(1-v) ∧ ((m+r:ℕ):ℝ)*(z*(1-v)) ≤ A := by
  have hs : 0 ≤ z*(1-v) := mul_nonneg hz (sub_nonneg.mpr hv.2)
  have ht : z*(1-v) ≤ z := mul_le_of_le_one_right hz (by linarith [hv.1])
  have hu : ((m+r:ℕ):ℝ) ≤ ((m+r+1:ℕ):ℝ) := by exact_mod_cast (show m+r ≤ m+r+1 by omega)
  exact ⟨hs, (mul_le_mul hu ht hs (Nat.cast_nonneg _)).trans hb⟩

theorem down_congr {f g : ℝ → ℝ} {A : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hfg : LocalEq f g A) (r : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hb : ((m+r:ℕ):ℝ)*z ≤ A) :
    down m f r z = down m g r z := by
  induction r generalizing z with
  | zero =>
    apply cube_congr m hfg hz
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    simp only [Nat.add_zero] at hb
    nlinarith
  | succ r ih =>
    simp only [down]
    apply mix_congr
    intro v hv
    have h := prev_arg hz (show ((m+r+1:ℕ):ℝ)*z ≤ A from hb) hv
    rw [hfg _ (new_arg hz (show ((m+r+1:ℕ):ℝ)*z ≤ A from hb) hv), ih h.1 h.2]

end Maxima
