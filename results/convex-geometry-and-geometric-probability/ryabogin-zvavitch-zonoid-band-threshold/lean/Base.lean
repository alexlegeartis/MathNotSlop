import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.Function

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace RZ
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := sphere (0 : E n) 1
abbrev F (n : ℕ) := S n → ℝ
variable {n : ℕ}

def dot (u v : S n) : ℝ := ⟪(u : E n), (v : E n)⟫
@[simp] theorem norm_s (u : S n) : ‖(u : E n)‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using u.property
@[simp] theorem dot_self (u : S n) : dot u u = 1 := inner_self_eq_one_of_norm_eq_one (norm_s u)
theorem dot_comm (u v : S n) : dot u v = dot v u := real_inner_comm _ _
@[simp] theorem dot_neg_l (u v : S n) : dot (-u) v = -dot u v := by simp [dot]
@[simp] theorem dot_neg_r (u v : S n) : dot u (-v) = -dot u v := by simp [dot]
theorem abs_dot_le (u v : S n) : |dot u v| ≤ 1 := by
  simpa [dot] using abs_real_inner_le_norm (u : E n) (v : E n)
theorem dot_le (u v : S n) : dot u v ≤ 1 := le_trans (le_abs_self _) (abs_dot_le u v)
theorem dot_eq_one (u v : S n) : dot u v = 1 ↔ u = v := by
  rw [dot, inner_eq_one_iff_of_norm_eq_one (norm_s u) (norm_s v), Subtype.coe_inj]
theorem dot_eq_neg_one (u v : S n) : dot u v = -1 ↔ u = -v := by
  rw [← neg_inj, neg_neg, ← dot_neg_r, dot_eq_one]

def pole (hn : 0 < n) : S n :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp [mem_sphere, dist_zero_right]⟩

def Smooth (h : F n) : Prop := ∃ H : E n → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) H ∧ ∀ u : S n, h u = H u

def Even (h : F n) : Prop := ∀ u, h (-u) = h u

def ES (h : F n) : Prop := Smooth h ∧ Even h

theorem Smooth.continuous {h : F n} (hs : Smooth h) : Continuous h := by
  obtain ⟨H, hH, he⟩ := hs
  have heq : h = H ∘ Subtype.val := funext he
  rw [heq]; exact hH.continuous.comp continuous_subtype_val

theorem ES.continuous {h : F n} (hs : ES h) : Continuous h := hs.1.continuous

theorem ES.const (c : ℝ) : ES (fun _ : S n => c) := ⟨⟨fun _ => c, contDiff_const, fun _ => rfl⟩, fun _ => rfl⟩
theorem ES.add {f g : F n} (hf : ES f) (hg : ES g) : ES (fun x => f x + g x) := by
  obtain ⟨⟨F, hF, eF⟩, sF⟩ := hf; obtain ⟨⟨G, hG, eG⟩, sG⟩ := hg
  exact ⟨⟨fun x => F x + G x, hF.add hG, fun x => by dsimp; rw [eF, eG]⟩,
    fun x => by dsimp; rw [sF, sG]⟩
theorem ES.sub {f g : F n} (hf : ES f) (hg : ES g) : ES (fun x => f x - g x) := by
  obtain ⟨⟨F, hF, eF⟩, sF⟩ := hf; obtain ⟨⟨G, hG, eG⟩, sG⟩ := hg
  exact ⟨⟨fun x => F x - G x, hF.sub hG, fun x => by dsimp; rw [eF, eG]⟩,
    fun x => by dsimp; rw [sF, sG]⟩
theorem ES.mul_const {f : F n} (hf : ES f) (c : ℝ) : ES (fun x => c * f x) := by
  obtain ⟨⟨F, hF, eF⟩, sF⟩ := hf
  exact ⟨⟨fun x => c * F x, contDiff_const.mul hF, fun x => by dsimp; rw [eF]⟩, fun x => by dsimp; rw [sF]⟩

def base (ξ : S n) : F n := fun u => 1 - dot ξ u ^ 2

theorem base_ES (ξ : S n) : ES (base ξ) := by
  refine ⟨⟨fun u => 1 - ⟪(ξ : E n), u⟫ ^ 2, ?_, fun _ => rfl⟩, ?_⟩
  · exact contDiff_const.sub ((ContDiff.inner ℝ contDiff_const contDiff_id).pow 2)
  · intro u; simp [base]
theorem base_nonneg (ξ u : S n) : 0 ≤ base ξ u := by
  have h := abs_dot_le ξ u
  rw [abs_le] at h
  dsimp [base]; nlinarith [mul_nonneg (show 0 ≤ 1 + dot ξ u by linarith) (show 0 ≤ 1 - dot ξ u by linarith)]
@[simp] theorem base_pole (ξ : S n) : base ξ ξ = 0 := by simp [base]
@[simp] theorem base_antipode (ξ : S n) : base ξ (-ξ) = 0 := by simp [base]
theorem base_pos (ξ u : S n) (h1 : u ≠ ξ) (h2 : u ≠ -ξ) : 0 < base ξ u := by
  have h := abs_dot_le ξ u
  rw [abs_le] at h
  have a : dot ξ u ≠ 1 := fun e => h1 ((dot_eq_one ξ u).mp e).symm
  have b : dot ξ u ≠ -1 := by
    intro e; apply h2; rw [dot_comm] at e; exact (dot_eq_neg_one u ξ).mp e
  change 0 < 1 - dot ξ u ^ 2
  have hl : -1 < dot ξ u := lt_of_le_of_ne h.1 (Ne.symm b)
  have hu : dot ξ u < 1 := lt_of_le_of_ne h.2 a
  nlinarith [mul_pos (show 0 < 1 + dot ξ u by linarith) (show 0 < 1 - dot ξ u by linarith)]

-- Surface measure on the actual unit sphere. Hausdorff normalization differs
-- from ordinary surface measure by a fixed positive dimensional constant.
def sigma (n : ℕ) : Measure (S n) := Measure.hausdorffMeasure ((n : ℝ) - 1)

def cosMeasure (μ : Measure (S n)) : F n := fun u => ∫ v, |dot u v| ∂μ

def C (g : F n) : F n := fun u => ∫ v, |dot u v| * g v ∂sigma n

def Zonoid (h : F n) : Prop := ∃ μ : Measure (S n), IsFiniteMeasure μ ∧ cosMeasure μ = h

def Belt (ε : ℝ) (x : S n) : Set (S n) := {u | |dot x u| < ε}

theorem continuous_dot (x : S n) : Continuous (dot x) := continuous_const.inner continuous_subtype_val

theorem isOpen_Belt (ε : ℝ) (x : S n) : IsOpen (Belt ε x) := isOpen_lt (continuous_dot x).abs continuous_const

end RZ
