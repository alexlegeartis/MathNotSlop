import Hardy
import Disk

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace AV

def disk : Set ℂ := Metric.ball 0 1

-- The p-th power of the usual Hardy quasi-norm, without the harmless factor 1/(2π).
def hardyGrowth (p : ℝ) (f : ℂ→ℂ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // r∈Ioo 0 1}, ∫⁻ t, ENNReal.ofReal (‖f (sample r t)‖^p) ∂arcμ

-- Integration along the straight segment from 0 to z.
def volterra (g f : ℂ→ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0:ℝ)..1, z*f ((t:ℂ)*z)*deriv g ((t:ℂ)*z)

def BoundedVolterra (p : ℝ) (g : ℂ→ℂ) : Prop :=
  ∃ C : ℝ≥0∞, C≠∞ ∧ ∀ f : ℂ→ℂ, Hardy p f →
    Hardy p (volterra g f) ∧ hardyGrowth p (volterra g f)≤C*hardyGrowth p f

def shiftOp (g : ℂ→ℂ) (lam : ℂ) (f : ℂ→ℂ) (z : ℂ) : ℂ := lam*f z-volterra g f z

-- Functions are identified by their restrictions to the disk. Surjectivity,
-- uniqueness modulo that restriction, and a uniform bound for the inverse.
def Resolvent (p : ℝ) (g : ℂ→ℂ) (lam : ℂ) : Prop :=
  ∃ C : ℝ≥0∞, C≠∞ ∧ ∀ h : ℂ→ℂ, Hardy p h →
    ∃ f : ℂ→ℂ, Hardy p f ∧ EqOn (shiftOp g lam f) h disk ∧
      hardyGrowth p f≤C*hardyGrowth p h ∧
      ∀ u : ℂ→ℂ, Hardy p u → EqOn (shiftOp g lam u) h disk → EqOn u f disk

def spec (p : ℝ) (g : ℂ→ℂ) : Set ℂ := {lam | ¬Resolvent p g lam}

theorem Hardy_one (p : ℝ) : Hardy p (fun _=>1) := by
  refine ⟨differentiableOn_const (1:ℂ),volume arc,?_,?_⟩
  · unfold arc; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  · intro r hr
    simp [arcμ,lintegral_const]

theorem volterra_zero (g f : ℂ→ℂ) : volterra g f 0=0 := by
  simp [volterra]

theorem zero_spectral (p : ℝ) (g : ℂ→ℂ) : 0∈spec p g := by
  rintro ⟨C,hC,h⟩
  obtain ⟨f,hf,he,_,_⟩ := h (fun _=>1) (Hardy_one p)
  have hz : (0:ℂ)∈disk := by simp [disk,Metric.mem_ball]
  have hh := he hz
  simp [shiftOp,volterra_zero] at hh
end AV
