import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ASR
abbrev Plane := ℝ × ℝ
noncomputable def center : Plane := (91502145/10^8,13217610/10^8)
noncomputable def rho : ℝ := 1/10^6
noncomputable def phase (a b : ℝ) (w : Plane) := (a*w.1+b*w.2)/2
noncomputable def F1 (w : Plane) : ℝ := ((1:ℝ)/1) * Real.cos (phase (0) (0) w) + ((1:ℝ)/1) * Real.cos (phase (2) (0) w) + ((1:ℝ)/1) * Real.cos (phase (4) (0) w) + ((1:ℝ)/1) * Real.cos (phase (4) (2) w) + ((1:ℝ)/1) * Real.cos (phase (6) (2) w) + ((-1:ℝ)/1) * Real.cos (phase (1) (-2) w) + ((-1:ℝ)/1) * Real.cos (phase (1) (0) w) + ((1:ℝ)/1) * Real.cos (phase (-4) (-4) w) + ((1:ℝ)/1) * Real.cos (phase (-2) (-4) w) + ((1:ℝ)/1) * Real.cos (phase (0) (-4) w) + ((1:ℝ)/1) * Real.cos (phase (0) (-2) w)
noncomputable def F2 (w : Plane) : ℝ := ((1:ℝ)/1) * Real.sin (phase (0) (0) w) + ((1:ℝ)/1) * Real.sin (phase (2) (0) w) + ((1:ℝ)/1) * Real.sin (phase (4) (0) w) + ((1:ℝ)/1) * Real.sin (phase (4) (2) w) + ((1:ℝ)/1) * Real.sin (phase (6) (2) w) + ((-1:ℝ)/1) * Real.sin (phase (1) (-2) w) + ((-1:ℝ)/1) * Real.sin (phase (1) (0) w) + ((1:ℝ)/1) * Real.sin (phase (-4) (-4) w) + ((1:ℝ)/1) * Real.sin (phase (-2) (-4) w) + ((1:ℝ)/1) * Real.sin (phase (0) (-4) w) + ((1:ℝ)/1) * Real.sin (phase (0) (-2) w)
noncomputable def d11 (w : Plane) : ℝ := ((-1:ℝ)/1) * Real.sin (phase (2) (0) w) + ((-2:ℝ)/1) * Real.sin (phase (4) (0) w) + ((-2:ℝ)/1) * Real.sin (phase (4) (2) w) + ((-3:ℝ)/1) * Real.sin (phase (6) (2) w) + ((1:ℝ)/2) * Real.sin (phase (1) (-2) w) + ((1:ℝ)/2) * Real.sin (phase (1) (0) w) + ((2:ℝ)/1) * Real.sin (phase (-4) (-4) w) + ((1:ℝ)/1) * Real.sin (phase (-2) (-4) w)
noncomputable def d12 (w : Plane) : ℝ := ((-1:ℝ)/1) * Real.sin (phase (4) (2) w) + ((-1:ℝ)/1) * Real.sin (phase (6) (2) w) + ((-1:ℝ)/1) * Real.sin (phase (1) (-2) w) + ((2:ℝ)/1) * Real.sin (phase (-4) (-4) w) + ((2:ℝ)/1) * Real.sin (phase (-2) (-4) w) + ((2:ℝ)/1) * Real.sin (phase (0) (-4) w) + ((1:ℝ)/1) * Real.sin (phase (0) (-2) w)
noncomputable def d21 (w : Plane) : ℝ := ((1:ℝ)/1) * Real.cos (phase (2) (0) w) + ((2:ℝ)/1) * Real.cos (phase (4) (0) w) + ((2:ℝ)/1) * Real.cos (phase (4) (2) w) + ((3:ℝ)/1) * Real.cos (phase (6) (2) w) + ((-1:ℝ)/2) * Real.cos (phase (1) (-2) w) + ((-1:ℝ)/2) * Real.cos (phase (1) (0) w) + ((-2:ℝ)/1) * Real.cos (phase (-4) (-4) w) + ((-1:ℝ)/1) * Real.cos (phase (-2) (-4) w)
noncomputable def d22 (w : Plane) : ℝ := ((1:ℝ)/1) * Real.cos (phase (4) (2) w) + ((1:ℝ)/1) * Real.cos (phase (6) (2) w) + ((1:ℝ)/1) * Real.cos (phase (1) (-2) w) + ((-2:ℝ)/1) * Real.cos (phase (-4) (-4) w) + ((-2:ℝ)/1) * Real.cos (phase (-2) (-4) w) + ((-2:ℝ)/1) * Real.cos (phase (0) (-4) w) + ((-1:ℝ)/1) * Real.cos (phase (0) (-2) w)

noncomputable def F (w : Plane) : Plane := (F1 w,F2 w)
noncomputable def matrix (w : Plane) : Plane :=
  ((-228*w.1+424*w.2)/100,(286*w.1-564*w.2)/100)
noncomputable def T (w : Plane) : Plane := w - matrix (F w)
noncomputable def R (w : Plane) : Plane :=
  (d11 center*w.1+d12 center*w.2,d21 center*w.1+d22 center*w.2)
theorem norms (w : Plane) : ‖w‖ = max |w.1| |w.2| := by
  simp [Prod.norm_def,Real.norm_eq_abs]
theorem norm_le_iff (w : Plane) (r : ℝ) : ‖w‖≤r ↔ |w.1|≤r ∧ |w.2|≤r := by
  rw [norms,max_le_iff]
theorem norm_fst (w : Plane) : |w.1|≤‖w‖ := by rw [norms]; exact le_max_left ..
theorem norm_snd (w : Plane) : |w.2|≤‖w‖ := by rw [norms]; exact le_max_right ..
theorem matrix_bound (w : Plane) : ‖matrix w‖≤(17/2:ℝ)*‖w‖ := by
  have h1 := abs_le.mp (norm_fst w)
  have h2 := abs_le.mp (norm_snd w)
  rw [norm_le_iff]; constructor <;> rw [abs_le] <;> dsimp [matrix] <;> constructor <;> linarith
theorem matrix_inj0 (w : Plane) (h : matrix w=0) : w=0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp [matrix] at h1 h2
  apply Prod.ext <;> dsimp <;> linarith
end ASR
