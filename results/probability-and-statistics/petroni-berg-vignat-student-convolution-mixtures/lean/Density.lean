import Normalize
import GridIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace StudentMix

-- Here d is a predecessor, so the literal dimension d+1 is always positive.
abbrev Space (d:ℕ) := EuclideanSpace ℝ (Fin (d+1))
def dim (d:ℕ):ℝ := (d:ℝ)+1
lemma dim_pos (d:ℕ):0<dim d:=by unfold dim; positivity

def axis (d:ℕ) (u:ℝ):Space d := EuclideanSpace.single (0:Fin (d+1)) u
lemma axis_norm (d:ℕ) (u:ℝ):‖axis d u‖=|u|:=by
  unfold axis; simp [Real.norm_eq_abs]

-- Γ(ν+1)=νΓ(ν) gives a continuous nonnegative extension at ν=0.
def Acoef (d:ℕ) (ν:ℝ):ℝ :=
  Real.Gamma (max ν 0+dim d/2)*max ν 0/(Real.pi^(dim d/2)*Real.Gamma (max ν 0+1))
lemma Acoef_nonneg (d:ℕ) (ν:ℝ):0≤Acoef d ν:=by
  unfold Acoef
  have H:0≤max ν 0:=le_max_right _ _
  exact div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith [dim_pos d])).le H)
    (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by linarith)).le)
lemma Acoef_pos (d:ℕ) {ν:ℝ} (hν:0<ν):0<Acoef d ν:=by
  unfold Acoef; rw [max_eq_left hν.le]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith [dim_pos d])) hν)
    (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith)))
lemma Acoef_eq (d:ℕ) {ν:ℝ} (hν:0<ν):Acoef d ν=
    Real.Gamma (ν+dim d/2)/(Real.pi^(dim d/2)*Real.Gamma ν):=by
  unfold Acoef; rw [max_eq_left hν.le,Real.Gamma_add_one hν.ne']
  field_simp [hν.ne',(Real.Gamma_pos_of_pos hν).ne',(Real.rpow_pos_of_pos Real.pi_pos _).ne']

lemma gamma_shift_cont {b:ℝ} (hb:0<b):
    Continuous (fun ν:ℝ=>Real.Gamma (max ν 0+b)):=by
  have H:Continuous (fun x:ℝ=>max x 0):=continuous_id.max continuous_const
  apply continuous_iff_continuousAt.mpr
  intro x
  have Hpos:0<max x 0+b:=by linarith [le_max_right x 0]
  have Hd:DifferentiableAt ℝ Real.Gamma (max x 0+b):=Real.differentiableAt_Gamma (fun n=>by
    linarith [Nat.cast_nonneg (α:=ℝ) n])
  have Hc:ContinuousAt (fun ν:ℝ=>max ν 0+b) x:=(H.add continuous_const).continuousAt
  exact ContinuousAt.comp' (f:=fun ν:ℝ=>max ν 0+b) (g:=Real.Gamma) (x:=x) Hd.continuousAt Hc

lemma Acoef_cont (d:ℕ):Continuous (Acoef d):=by
  unfold Acoef
  have H:Continuous (fun x:ℝ=>max x 0):=continuous_id.max continuous_const
  apply Continuous.div
  · exact (gamma_shift_cont (by linarith [dim_pos d])).mul H
  · exact continuous_const.mul (gamma_shift_cont zero_lt_one)
  · intro x
    exact mul_ne_zero (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      (Real.Gamma_pos_of_pos (by linarith [le_max_right x 0])).ne'

def scaledDensity (d:ℕ) (ν c:ℝ) (x:Space d):ℝ :=
  c^(-dim d)*Acoef d ν*(1+(‖x‖/c)^2)^(-(max ν 0+dim d/2))

lemma scaledDensity_nonneg (d:ℕ) (ν:ℝ) {c:ℝ} (hc:0<c) (x:Space d):
    0≤scaledDensity d ν c x:=by
  unfold scaledDensity
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (Acoef_nonneg d ν)) (Real.rpow_nonneg (by positivity) _)

lemma scaledDensity_cont (d:ℕ) (c:ℝ):
    Continuous (fun z:ℝ×Space d=>scaledDensity d z.1 c z.2):=by
  unfold scaledDensity
  have H1:Continuous (fun z:ℝ×Space d=>1+(‖z.2‖/c)^2):=by fun_prop
  have H2:Continuous (fun z:ℝ×Space d=>-(max z.1 0+dim d/2)):=by fun_prop
  have H3:Continuous (fun z:ℝ×Space d=>(1+(‖z.2‖/c)^2)^(-(max z.1 0+dim d/2))):=
    H1.rpow H2 (fun z=>Or.inl (by positivity))
  exact (continuous_const.mul ((Acoef_cont d).comp continuous_fst)).mul H3

def invRadial (d:ℕ) (g:ℝ→ℝ) (x:Space d):ℝ :=
  (2*Real.pi)^(-dim d)*∫ y:Space d, Real.cos (inner ℝ x y) * g ‖y‖
def powerDensity (d:ℕ) (ν c:ℝ) : Space d→ℝ := invRadial d (fun u=>k ν u^c)

def DensityEquation (d:ℕ) (ν c:ℝ) (μ:Measure ℝ):Prop :=
  ∀ x:Space d,Integrable (fun s=>scaledDensity d s c x) μ ∧
    (∫ s,scaledDensity d s c x ∂μ)=powerDensity d ν c x

-- Individual density normalization/characteristic transform and inversion:
-- BV (2008), eq. (1), pp.2–4, elementary positive scaling and ordinary
-- Fourier inversion.  No assertion about a mixing measure appears here.
structure FourierPrior : Prop where
  density_mass:∀ d ν c,0<ν→0<c→Integrable (scaledDensity d ν c) ∧
    (∫ x,scaledDensity d ν c x)=1
  density_char:∀ d ν c,0<ν→0<c→∀ u:Space d,
    (∫ x,Real.cos (inner ℝ u x) * scaledDensity d ν c x)=k ν (c*‖u‖)
  power_char:∀ d ν c,0<ν→0<c→∀ u:Space d,
    (∫ x,Real.cos (inner ℝ u x) * powerDensity d ν c x)=k ν ‖u‖^c
  scaled_inverse:∀ d ν c,0<ν→0<c→∀ x:Space d,
    invRadial d (fun t=>k ν (c*t)) x=scaledDensity d ν c x
  cauchy:∀ t:ℝ,0≤t→k (1/2) t=Real.exp (-t)

-- Fubini for the arbitrary mixture is checked against the actual density
-- functions, not included in the prior Fourier facts.
lemma density_to_cf (F:FourierPrior) (d:ℕ) {ν c:ℝ}
    (hν:0<ν) (hc:0<c) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hp:∀ᵐ s ∂μ,0<s) (H:DensityEquation d ν c μ):CFEquation ν c μ:=by
  intro t ht
  let u:=axis d t
  have hu:‖u‖=t:=by rw [axis_norm,abs_of_pos ht]
  let g:ℝ×Space d→ℝ:=fun z=>scaledDensity d z.1 c z.2
  have hgm:Measurable g:=(scaledDensity_cont d c).measurable
  have hg:Integrable g (μ.prod volume):=by
    apply (integrable_prod_iff hgm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hp] with s hs
      exact (F.density_mass d s c hs hc).1
    · apply (integrable_const (1:ℝ)).congr
      filter_upwards [hp] with s hs
      have hh:∀ x:Space d,‖g (s,x)‖=scaledDensity d s c x:=fun x=>Real.norm_of_nonneg (scaledDensity_nonneg d s hc x)
      simp_rw [hh]
      exact (F.density_mass d s c hs hc).2.symm
  let q:ℝ×Space d→ℝ:=fun z=>Real.cos (inner ℝ u z.2) * g z
  have hqm:Measurable q:=by
    unfold q
    exact (show Continuous (fun z:ℝ×Space d=>Real.cos (inner ℝ u z.2)) by fun_prop).measurable.mul hgm
  have hq:Integrable q (μ.prod volume):=by
    apply hg.mono hqm.aestronglyMeasurable
    apply ae_of_all
    intro z
    unfold q
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have he:∀ᵐ s ∂μ,(∫ x,q (s,x))=k s (c*t):=by
    filter_upwards [hp] with s hs
    rw [←hu]
    exact F.density_char d s c hs hc u
  have hi:Integrable (fun s=>k s (c*t)) μ:=hq.integral_prod_left.congr he
  refine ⟨hi,?_⟩
  rw [←integral_congr_ae he]
  have Hswap:(∫ s,∫ x,q (s,x) ∂volume ∂μ)=∫ x,∫ s,q (s,x) ∂μ :=integral_integral_swap hq
  rw [Hswap]
  have hEq:∀ x:Space d,(∫ s,q (s,x) ∂μ)=Real.cos (inner ℝ u x) * powerDensity d ν c x:=by
    intro x
    change (∫ s,Real.cos (inner ℝ u x)*scaledDensity d s c x ∂μ)=_
    rw [integral_const_mul,(H x).2]
  simp_rw [hEq]
  rw [F.power_char d ν c hν hc u,hu]

-- Exact one-dimensional (and radial d-dimensional) tail prior: BV 2008,
-- Theorem 2, printed p.5. Specialized to the coordinate ray.
def TailPrior : Prop :=
  ∀ d ν c,0<ν→0<c→Tendsto (fun r:ℝ=>r^(2*ν+dim d)*powerDensity d ν c (axis d r)) atTop
    (𝓝 (c*Acoef d ν))

end StudentMix
