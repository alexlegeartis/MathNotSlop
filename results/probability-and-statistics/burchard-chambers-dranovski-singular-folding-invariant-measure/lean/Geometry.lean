import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal Classical
namespace BCD

abbrev C := AddCircle (2 * Real.pi)
instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def s (b x : C) : ℝ := Real.Angle.sin (x - b : Real.Angle)
def R (b x : C) : C := b + b - x

def Hpos (b : C) : Set C := {x | 0 < s b x}
def Hneg (b : C) : Set C := {x | s b x < 0}

def Fpos (b : C) : C → C := (Hpos b).piecewise id (R b)
def Fneg (b : C) : C → C := (Hneg b).piecewise id (R b)

def T (b x : C) : C := (b + b) + x

theorem R_invol (b : C) : Involutive (R b) := by
  intro x; unfold R; abel

theorem R_comp (b : C) : R b ∘ R 0 = T b := by
  funext x; simp [R,T]

theorem s_R (b x : C) : s b (R b x) = -s b x := by
  unfold s R
  have h : b + b - x - b = -(x - b) := by abel
  rw [h]; exact Real.Angle.sin_neg _

theorem s_zero_fixed {b x : C} (h : s b x = 0) : R b x = x := by
  have h' : (x-b : Real.Angle) = 0 ∨ (x-b : Real.Angle) = (Real.pi : Real.Angle) :=
    Real.Angle.sin_eq_zero_iff.mp h
  have hd : (x-b)+(x-b) = 0 := by
    rcases h' with h'|h'
    · change x-b = 0 at h'; rw [h',add_zero]
    · change x-b = ((Real.pi:ℝ):C) at h'
      rw [h']; exact Real.Angle.coe_pi_add_coe_pi
  apply sub_eq_zero.mp
  calc R b x - x = -((x-b)+(x-b)) := by unfold R; abel
    _ = 0 := by rw [hd,neg_zero]

theorem s_continuous (b : C) : Continuous (s b) := by
  exact Real.Angle.continuous_sin.comp (continuous_id.sub continuous_const)

theorem R_continuous (b : C) : Continuous (R b) := by unfold R; fun_prop

theorem hp_meas (b : C) : MeasurableSet (Hpos b) :=
  (s_continuous b).measurable (measurableSet_Ioi (a:=0))
theorem hn_meas (b : C) : MeasurableSet (Hneg b) :=
  (s_continuous b).measurable (measurableSet_Iio (a:=0))

theorem fp_meas (b : C) : Measurable (Fpos b) :=
  measurable_id.piecewise (hp_meas b) (R_continuous b).measurable

theorem fn_meas (b : C) : Measurable (Fneg b) :=
  measurable_id.piecewise (hn_meas b) (R_continuous b).measurable

theorem fold_pairs (b x : C) :
  (Fpos b x = x ∧ Fneg b x = R b x) ∨ (Fpos b x = R b x ∧ Fneg b x = x) := by
  rcases lt_trichotomy (s b x) 0 with h|h|h
  · right; simp [Fpos,Fneg,Set.piecewise,Hpos,Hneg,h,not_lt_of_ge h.le]
  · left; simp [Fpos,Fneg,Set.piecewise,Hpos,Hneg,h,s_zero_fixed h]
  · left; simp [Fpos,Fneg,Set.piecewise,Hpos,Hneg,h,not_lt_of_ge h.le]

theorem fold_reflect (b x : C) : R b (Fpos b x) = Fneg b x := by
  rcases fold_pairs b x with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
  exact R_invol b x

theorem cover (b : C) (hb : addOrderOf (b+b) = 0) (x : C) :
  x ∈ Hpos 0 ∨ x ∈ Hneg 0 ∨ x ∈ Hpos b ∨ x ∈ Hneg b := by
  by_contra! h
  simp only [Hpos,Hneg,mem_setOf_eq,not_lt] at h
  have hx : s 0 x = 0 := le_antisymm h.1 h.2.1
  have hy : s b x = 0 := le_antisymm h.2.2.1 h.2.2.2
  have e₁ := s_zero_fixed hx
  have e₂ := s_zero_fixed hy
  have hb' : b+b ≠ 0 := by intro h; rw [h,addOrderOf_zero] at hb; omega
  apply hb'
  unfold R at e₁ e₂
  simp at e₁
  calc b+b = (b+b-x)+x := by abel
    _ = x+x := by rw [e₂]
    _ = 0 := by nth_rw 1 [← e₁]; abel

theorem dense_rotation (b : C) (hb : addOrderOf (b+b) = 0) :
    DenseRange (fun n : ℤ => n • (b+b)) := AddCircle.denseRange_zsmul_iff.mpr hb

theorem explicit_angle : addOrderOf ((↑(Real.pi * (Real.sqrt 2 - 1)) : C) +
    (↑(Real.pi * (Real.sqrt 2 - 1)) : C)) = 0 := by
  apply AddCircle.denseRange_zsmul_iff.mp
  rw [← AddCircle.coe_add, AddCircle.denseRange_zsmul_coe_iff]
  have he : (Real.pi * (Real.sqrt 2 - 1) + Real.pi * (Real.sqrt 2 - 1)) /
      (2 * Real.pi) = Real.sqrt 2 - 1 := by field_simp [Real.pi_ne_zero]; ring
  rw [he]
  simpa using (irrational_sub_intCast_iff (m:=1)).mpr irrational_sqrt_two
end BCD
