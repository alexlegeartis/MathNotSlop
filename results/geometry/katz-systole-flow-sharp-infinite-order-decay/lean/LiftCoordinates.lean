module

public import IntrinsicLength

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

open intervalIntegral
variable [NeZero m]
namespace Up
variable {G}

def z (j : Fin m) : Ambient m d →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun x ↦ x.fst j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

def w (i : Fin d) : Ambient m d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x ↦ x.snd i
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

variable (p : Up G)

def pos (s : ℝ) : Ambient m d := G.R • (p.path s).1.val
def speed (s : ℝ) : Ambient m d :=
  G.R • dIncl (n := dim m d) (p.path s).1 (p.vel s).1

lemma c1 : ContDiff ℝ 1 p.pos := by
  have hc : ContMDiff 𝓘(ℝ) (𝓡 (dim m d)) 1 (Prod.fst ∘ p.path) := contMDiff_fst.comp p.smooth
  have hd : ContMDiff 𝓘(ℝ) 𝓘(ℝ,Ambient m d) 1 (fun s ↦ (p.path s).1.val) :=
    contMDiff_coe_sphere.comp hc
  exact (contDiff_const (c := G.R)).smul hd.contDiff

lemma speed_deriv (s : ℝ) : HasDerivAt p.pos (p.speed s) s := by
  let i : S m d → Ambient m d := Subtype.val
  let f := Prod.fst ∘ p.path
  have hf : ContMDiff 𝓘(ℝ) (𝓡 (dim m d)) 1 f := contMDiff_fst.comp p.smooth
  have hi : ContMDiff (𝓡 (dim m d)) 𝓘(ℝ, Ambient m d) 1 i := contMDiff_coe_sphere
  have hd := ((hi.comp hf).contDiff.differentiable (by simp) s).hasDerivAt
  have he : deriv (i ∘ f) s = dIncl (n := dim m d) (p.path s).1 (p.vel s).1 := by
    have hu := mfderiv_comp_apply s (hi.mdifferentiable (by simp) (f s))
      (hf.mdifferentiable (by simp) s) (1 : ℝ)
    have ht : mfderiv 𝓘(ℝ) (𝓡 (dim m d)) f s 1 = (p.vel s).1 := by
      unfold f
      rw [mfderiv_comp_apply s mdifferentiableAt_fst (p.smooth.mdifferentiable (by simp) s), mfderiv_fst]
      rfl
    erw [ht, mfderiv_eq_fderiv] at hu
    exact hu
  rw [he] at hd
  exact hd.const_smul G.R

lemma speed_cont : Continuous p.speed := by
  rw [show p.speed = deriv p.pos from funext fun s ↦ (p.speed_deriv s).deriv.symm]
  exact (contDiff_one_iff_deriv.mp p.c1).2

lemma tder (s : ℝ) : HasDerivAt (fun t ↦ (p.path t).2) (p.vel s).2 s := by
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (Prod.snd ∘ p.path) := contMDiff_snd.comp p.smooth
  have hd := (hc.contDiff.differentiable (by simp) s).hasDerivAt
  have he : mfderiv 𝓘(ℝ) 𝓘(ℝ) (Prod.snd ∘ p.path) s 1 = (p.vel s).2 := by
    rw [mfderiv_comp_apply s mdifferentiableAt_snd (p.smooth.mdifferentiable (by simp) s), mfderiv_snd]
    rfl
  rw [mfderiv_eq_fderiv] at he
  rw [show (p.vel s).2 = deriv (Prod.snd ∘ p.path) s from he.symm]
  exact hd

def coords : Lift G where
  k := p.k
  nz := p.nz
  z j s := (p.pos s).fst j
  w i s := (p.pos s).snd i
  τ s := (p.path s).2
  dz j s := (p.speed s).fst j
  dw i s := (p.speed s).snd i
  v s := (p.vel s).2
  zder j s := (z (d := d) j).hasFDerivAt.comp_hasDerivAt s (p.speed_deriv s)
  wder i s := (w (m := m) i).hasFDerivAt.comp_hasDerivAt s (p.speed_deriv s)
  τder := p.tder
  dzc j := (z (d := d) j).continuous.comp p.speed_cont
  dwc i := (w (m := m) i).continuous.comp p.speed_cont
  vc := by
    have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (Prod.snd ∘ p.path) := contMDiff_snd.comp p.smooth
    have h : (fun s ↦ (p.vel s).2) = deriv (Prod.snd ∘ p.path) :=
      funext fun s ↦ (p.tder s).deriv.symm
    rw [h]
    exact (contDiff_one_iff_deriv.mp hc.contDiff).2
  sphere s _ := by
    rw [← norm_sq]
    simp [pos,norm_smul]
  twist j := by
    rw [pos,pos,p.closes]
    change G.R • (phase ((p.k : ℝ) * G.θ j) 1 * _) = _ * (G.R • _)
    rw [mul_smul_comm]; rfl
  fixed i := by rw [pos,pos,p.closes]; rfl
  winding := by rw [p.closes]; rfl

theorem weight_coords (s : ℝ) : p.coords.u s = weight G (p.path s).1 := by
  unfold Lift.u weight
  rw [norm_sq]
  simp [coords,angular,pos,mul_pow,Real.norm_eq_abs]
  apply Finset.sum_congr rfl
  intros; ring

theorem hor_coords (s : ℝ) : p.coords.h s = (coverMetric G).inner (p.path s)
    (hor (p.path s) (p.vel s).1) (hor (p.path s) (p.vel s).1) := by
  change (∑ j, ‖(p.speed s).fst j‖^2) + (∑ i, ((p.speed s).snd i)^2) = _
  erw [← norm_sq,speed,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hh,real_inner_self_eq_norm_sq]

theorem vert_coords (s : ℝ) : p.coords.vert s = warp G (p.path s).1^2 * (p.vel s).2^2 := by
  rw [Lift.vert,weight_coords,warp_sq,div_eq_mul_inv,mul_comm]
  rfl

theorem norm_coords (s : ℝ) :
    (coverMetric G).inner (p.path s) (p.vel s) (p.vel s) = p.coords.h s + p.coords.vert s := by
  rw [hor_coords, vert_coords, cover_inner, pow_two ((p.vel s).2)]
  exact congrArg (· + warp G (p.path s).1^2 * ((p.vel s).2 * (p.vel s).2))
    (hh G (p.path s) (p.vel s).1 (p.vel s).1).symm

end Up

theorem meridian_vel (s : ℝ) : (meridian G).vel s = ver (north G,s) := by
  change mfderiv 𝓘(ℝ) (model m d) (fun t : ℝ ↦ (north G,t)) s 1 = _
  erw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,mfderiv_const,mfderiv_id]
  rfl

end Katz.Twist
