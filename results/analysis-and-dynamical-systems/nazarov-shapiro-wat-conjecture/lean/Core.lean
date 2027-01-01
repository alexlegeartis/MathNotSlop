import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace WAT
noncomputable section

def disk : Set ℂ := ball 0 1

def angles : Set ℝ := Icc 0 (2*Real.pi)

def cis (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

def m : Measure ℝ := ENNReal.ofReal (1/(2*Real.pi)) • volume.restrict angles

def DiskMap (φ:ℂ→ℂ) : Prop := DifferentiableOn ℂ φ disk ∧ MapsTo φ disk disk

def Rotation (φ:ℂ→ℂ) : Prop := ∃ ω:ℂ, ‖ω‖=1 ∧ ∀ z∈disk, φ z=ω*z

def r (n:ℕ) : ℝ := 1-1/((n:ℝ)+2)

def w (n:ℕ) (t:ℝ) : ℂ := (r n:ℂ)*cis t

def kernel (z:ℂ) (s:ℝ) : ℂ := 1-z*cis (-s)

def moment (μ:Measure ℝ) (n:ℕ) : ℂ := ∫ s, cis (-s)^n ∂μ

def coef (φ:ℂ→ℂ) (p k:ℕ) : ℂ := iteratedDeriv k (fun z=>φ z^p) 0 / (k.factorial:ℂ)

def DiagZero (φ:ℂ→ℂ) : Prop := ∀ j k:ℕ, Tendsto (fun n:ℕ=>coef φ (n+j) (n+k)) atTop (𝓝 0)

def cone (η:ℂ) (C:ℝ) : Set ℂ := {z | z∈disk ∧ ‖z-η‖≤C*(1-‖z‖)}

def Angular (f:ℂ→ℂ) (η L:ℂ) : Prop := ∀ C:ℝ, 0<C → Tendsto f (𝓝[cone η C] η) (𝓝 L)

def boundaryF (φ a:ℂ→ℂ) (z:ℂ) : ℂ := 1/(1-z*deriv φ (a z))

def parabolicTest (φ:ℂ→ℂ) (z:ℂ) : ℂ := z*deriv φ z-φ z

theorem disk_mem {z:ℂ} : z∈disk ↔ ‖z‖<1 := by simp [disk,Metric.mem_ball,dist_zero_right]

theorem disk_open : IsOpen disk := isOpen_ball

theorem zero_disk : (0:ℂ)∈disk := disk_mem.2 (by simp)

theorem angles_compact : IsCompact angles := isCompact_Icc

theorem cis_norm (t:ℝ) : ‖cis t‖=1 := Complex.norm_exp_ofReal_mul_I t

theorem cis_ne (t:ℝ) : cis t≠0 := Complex.exp_ne_zero _

theorem cis_add (t s:ℝ) : cis (t+s)=cis t*cis s := by unfold cis; push_cast; rw [add_mul,Complex.exp_add]

theorem cis_zero : cis 0=1 := by simp [cis]

theorem cis_mul_neg (s:ℝ) : cis s*cis (-s)=1 := by rw [←cis_add,add_neg_cancel,cis_zero]

theorem cis_neg (s:ℝ) : cis (-s)=(cis s)⁻¹ := by
  have h := cis_mul_neg s
  exact (eq_div_iff (cis_ne s)).2 (by rw [mul_comm]; exact h) |>.trans (one_div _)

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

theorem r_pos (n:ℕ) : 0<r n := by
  unfold r
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have h : 0<(n:ℝ)+2 := by linarith
  exact sub_pos.mpr ((div_lt_one h).2 (by linarith))

theorem r_lt_one (n:ℕ) : r n<1 := by unfold r; exact sub_lt_self _ (by positivity)

theorem r_ge_half (n:ℕ) : 1/2≤r n := by
  unfold r
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have h : 1/((n:ℝ)+2)≤1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem r_lim : Tendsto r atTop (𝓝 1) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hd : Tendsto (fun n:ℕ => (n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right _ _ hn
  have hi := tendsto_inv_atTop_zero.comp hd
  have hc : Tendsto (fun _:ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  unfold r
  simpa [Function.comp_def,one_div] using hc.sub hi

theorem w_norm (n:ℕ) (t:ℝ) : ‖w n t‖=r n := by rw [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (r_pos n),cis_norm,mul_one]

theorem w_disk (n:ℕ) (t:ℝ) : w n t∈disk := disk_mem.2 (by rw [w_norm]; exact r_lt_one n)

theorem w_lim (t:ℝ) : Tendsto (fun n=>w n t) atTop (𝓝 (cis t)) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp r_lim
  simpa [w,Function.comp_def] using h.mul_const (cis t)

theorem kernel_rad (n:ℕ) (t s:ℝ) : kernel (w n t) s=1-(r n:ℂ)*cis (t-s) := by
  unfold kernel w
  rw [show t-s=t+(-s) by ring,cis_add,mul_assoc]

theorem kernel_pos_re {z:ℂ} (hz:z∈disk) (s:ℝ) : 0<(kernel z s).re := by
  have h : ‖z*cis (-s)‖<1 := by rw [norm_mul,cis_norm,mul_one]; exact disk_mem.1 hz
  have hb := Complex.re_le_norm (z*cis (-s))
  change 0<1-(z*cis (-s)).re
  exact sub_pos.mpr (hb.trans_lt h)

theorem kernel_nonzero {z:ℂ} (hz:z∈disk) (s:ℝ) : kernel z s≠0 := by
  intro h; have hp := kernel_pos_re hz s; rw [h] at hp; simp at hp

theorem kernel_norm_le {z:ℂ} (hz:z∈disk) (s:ℝ) : ‖kernel z s‖≤2 := by
  have h := norm_sub_le (1:ℂ) (z*cis (-s)); rw [norm_one,norm_mul,cis_norm,mul_one] at h
  exact h.trans (by linarith [disk_mem.1 hz])

theorem kernel_same (n:ℕ) (t:ℝ) : kernel (w n t) t=(1-r n:ℝ) := by rw [kernel_rad,sub_self,cis_zero,mul_one]; push_cast; rfl

theorem m_prob : IsProbabilityMeasure m := by
  constructor
  rw [m,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,angles,Real.volume_Icc,sub_zero,←ENNReal.ofReal_mul (by positivity : 0≤1/(2*Real.pi))]
  rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi≠0),ENNReal.ofReal_one]

end
end WAT
