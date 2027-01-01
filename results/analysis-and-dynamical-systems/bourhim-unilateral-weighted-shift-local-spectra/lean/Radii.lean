import Growth
import LocalDefs
import Power
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section
namespace Weights
variable (W : Weights)
def r : ℝ := rate (fun n=>‖W.S^n‖)
def r3 : ℝ := rate W.beta
def rx (x : H) : ℝ := rate (fun n=>‖(W.S^n : H →L[ℂ] H) x‖)
lemma r_good : RateGood (fun n=>‖W.S^n‖) :=
  ⟨W.M,W.M_pos,1,zero_lt_one,fun n=>by simpa using W.S_pow_bound n⟩
lemma r3_good : RateGood W.beta := ⟨W.M,W.M_pos,1,zero_lt_one,fun n=>by simpa using W.beta_le n⟩
lemma rx_good (x : H) : RateGood (fun n=>‖(W.S^n : H →L[ℂ] H) x‖) := by
  refine ⟨W.M,W.M_pos,max 1 ‖x‖,by positivity,?_⟩
  intro n
  exact ((W.S^n : H →L[ℂ] H).le_opNorm x).trans
    (by rw [mul_comm]; exact mul_le_mul (le_max_right _ _) (W.S_pow_bound n) (norm_nonneg _) (by positivity))
lemma r_nonneg : 0≤W.r := rate_nonneg W.r_good
lemma r3_nonneg : 0≤W.r3 := rate_nonneg W.r3_good
lemma r3_le_r : W.r3≤W.r := rate_mono W.r3_good W.r_good W.beta_le_norm
lemma r_limsup : W.r=limsup (root (fun n=>‖W.S^n‖)) atTop :=
  rate_limsup (fun _=>norm_nonneg _) W.r_good
lemma r3_limsup : W.r3=limsup (root W.beta) atTop :=
  rate_limsup (fun n=>(W.beta_pos n).le) W.r3_good
lemma rx_limsup (x:H) : W.rx x=limsup (root (fun n=>‖(W.S^n : H →L[ℂ] H) x‖)) atTop :=
  rate_limsup (fun _=>norm_nonneg _) (W.rx_good x)
end Weights

/-- Bourhim (2004), Cor. 3.3, p.47, together with the classical
spectral radius formula (the sequence of roots tends to its limsup). -/
def SpectrumInput : Prop := ∀ W : Weights, spectrum ℂ W.S =
    Metric.closedBall 0 (limsup (root (fun n=>‖W.S^n‖)) atTop)

/-- Local spectra are contained in the ordinary spectrum (the union identity
is used in Bourhim, Cor. 3.3, p.47, citing Laursen–Neumann Prop. 1.3.2).
Also the origin is in each nonzero local spectrum (Prop. 3.1, p.46). -/
def LocalInput : Prop := ∀ (W : Weights) (x : H), x≠0 →
    0∈W.LocalSpec x ∧ W.LocalSpec x⊆spectrum ℂ W.S

/-- Already established implication: Bourhim (2004) Theorem 3.8, p.50. -/
def DunfordInput : Prop := ∀ W : Weights, W.CondC →
    limsup (root (fun n=>‖W.S^n‖)) atTop=limsup (root W.beta) atTop

lemma disk_spectrum (sp : SpectrumInput) (W : Weights) :
    spectrum ℂ W.S=Metric.closedBall 0 W.r := by rw [sp,W.r_limsup]
lemma dunford_eq (dc : DunfordInput) (W : Weights) (h : W.CondC) :
    W.r=W.r3 := by rw [W.r_limsup,W.r3_limsup]; exact dc W h

end
end Bourhim
