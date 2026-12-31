import Geometry
import Jensen
import Mathlib.MeasureTheory.Constructions.Pi
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators

-- Standard surface probability of the Euclidean unit sphere. These are
-- ordinary coordinate monomial moments (Folland 2001), not result-specific
-- support or curvature estimates.
structure SphericalProbability (d : ℕ) (μ : Measure (sphere d)) : Prop where
  full : ∀ U : Set (sphere d), IsOpen U → U.Nonempty → 0<μ U
  mean1 : ∀ j : Fin (d+2), E μ (fun u=>u.1 j)=0
  mean2 : ∀ j : Fin (d+2), E μ (fun u=>u.1 j^2)=1/(d+2:ℝ)
  mean4 : ∀ j : Fin (d+2), E μ (fun u=>u.1 j^4)=3/((d+2:ℝ)*(d+4:ℝ))
  mean22 : ∀ j l : Fin (d+2), j≠l → E μ (fun u=>u.1 j^2*u.1 l^2)=1/((d+2:ℝ)*(d+4:ℝ))
def SphereExistence : Prop := ∀ d, ∃ μ : Measure (sphere d), IsProbabilityMeasure μ ∧ SphericalProbability d μ

theorem coord_meas (d : ℕ) (j : Fin (d+2)) : Measurable (fun u : sphere d=>u.1 j) :=
  (measurable_pi_apply j).comp measurable_subtype_coe
theorem coord_cont (d : ℕ) (j : Fin (d+2)) : Continuous (fun u : sphere d=>u.1 j) :=
  (continuous_apply j).comp continuous_subtype_val
theorem f_cont (d : ℕ) : Continuous (f (d:=d)) := ((coord_cont d 0).pow 2).sub ((coord_cont d 1).pow 2)
theorem g_cont (d : ℕ) : Continuous (g (d:=d)) := ((coord_cont d 0).pow 2).add ((coord_cont d 1).pow 2)
theorem supp_cont (d : ℕ) (e : ℝ) : Continuous (supp (d:=d) e) := continuous_const.add (continuous_const.mul (f_cont d))
theorem h_supp {d : ℕ} (e : ℝ) (u : sphere d) : h f e u=supp e u := rfl
theorem coord_int {d : ℕ} (μ : Measure (sphere d)) [IsFiniteMeasure μ] (j : Fin (d+2)) (k : ℕ) :
    Integrable (fun u=>u.1 j^k) μ := by
  apply (NB.lift (M:=1) (by norm_num) (f:=fun u : sphere d=>u.1 j^k) _).integrable_lift μ ((coord_meas d j).pow_const k)
  intro x; rw [abs_pow]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (unit_coord_abs x j) k

theorem actual_moments {d : ℕ} {μ : Measure (sphere d)} [IsProbabilityMeasure μ] (sp : SphericalProbability d μ) :
    Moments μ (d+1) f g := by
  refine ⟨f_meas (coord_meas d),g_meas (coord_meas d),?_,?_,?_,?_,?_⟩
  · intro u; simpa [f,u.2] using f_bound u.1
  · intro u; simpa [g,u.2] using g_bound u.1
  · unfold f f0 E
    rw [integral_sub (coord_int μ 0 2) (coord_int μ 1 2)]
    change E μ (fun u=>u.1 0^2)-E μ (fun u=>u.1 1^2)=0
    rw [sp.mean2,sp.mean2,sub_self]
  · have hh : (fun u : sphere d=> f u^2)=fun u=>u.1 0^4+u.1 1^4-2*(u.1 0^2*u.1 1^2) := by
      funext u; unfold f f0; ring
    rw [hh]
    have hI' : Integrable (fun u : sphere d=>u.1 0^2*u.1 1^2) μ := by
      apply Integrable.of_bound (((coord_meas d 0).pow_const 2).mul ((coord_meas d 1).pow_const 2)).aestronglyMeasurable 1
      filter_upwards [] with u
      rw [Real.norm_eq_abs]
      change |u.1 0^2*u.1 1^2|≤1
      rw [abs_mul,abs_pow,abs_pow]
      have h0 := pow_le_pow_left₀ (abs_nonneg _) (unit_coord_abs u 0) 2
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (unit_coord_abs u 1) 2
      simp only [one_pow] at h0 h1
      exact mul_le_one₀ h0 (by positivity) h1
    unfold E
    rw [integral_sub (f:=fun u : sphere d=>u.1 0^4+u.1 1^4) (g:=fun u : sphere d=>2*(u.1 0^2*u.1 1^2))
      ((coord_int μ 0 4).add (coord_int μ 1 4)) (hI'.const_mul 2),
      integral_add (coord_int μ 0 4) (coord_int μ 1 4),integral_const_mul]
    change E μ (fun u=>u.1 0^4)+E μ (fun u=>u.1 1^4)-2*E μ (fun u=>u.1 0^2*u.1 1^2)=_
    rw [sp.mean4,sp.mean4,sp.mean22 0 1 Fin.zero_ne_one]
    unfold v
    push_cast
    ring
  · unfold E g g0
    rw [integral_add (coord_int μ 0 2) (coord_int μ 1 2)]
    change E μ (fun u=>u.1 0^2)+E μ (fun u=>u.1 1^2)=_
    rw [sp.mean2,sp.mean2]
    push_cast
    ring

theorem ae_constant_of_continuous {d : ℕ} {μ : Measure (sphere d)}
    (sp : SphericalProbability d μ) {H : sphere d→ℝ} (hc : Continuous H) {c : ℝ}
    (hae : H=ᵐ[μ] fun _=>c) : ∀ u, H u=c := by
  intro u
  by_contra hn
  let U : Set (sphere d) := {u|H u≠c}
  have hU : IsOpen U := (isOpen_ne (x:=c)).preimage hc
  have hp := sp.full U hU ⟨u,hn⟩
  have hzero : μ U=0 := by
    have hh : ∀ᵐ x ∂μ, H x=c := hae
    rw [Filter.Eventually,MeasureTheory.mem_ae_iff] at hh
    exact hh
  rw [hzero] at hp
  exact (lt_irrefl _ hp)

theorem supp_ae_nonconst {d : ℕ} {μ : Measure (sphere d)} (sp : SphericalProbability d μ) {e : ℝ} (he : e≠0) (c : ℝ) :
    ¬ (supp (d:=d) e)=ᵐ[μ] fun _=>c := by
  intro hh
  have ha := ae_constant_of_continuous sp (supp_cont d e) hh
  have h0:=ha (U 0)
  have h1:=ha (U 1)
  change 1+e*f0 (basis (d:=d) 0)=c at h0
  change 1+e*f0 (basis (d:=d) 1)=c at h1
  rw [f_basis_zero] at h0
  rw [f_basis_one] at h1
  apply he; linarith

theorem supp_meas (d : ℕ) (e : ℝ) : Measurable (supp (d:=d) e) := by
  unfold supp; exact measurable_const.add (measurable_const.mul (f_meas (coord_meas d)))
theorem supp_int {d : ℕ} (μ : Measure (sphere d)) [IsFiniteMeasure μ] (e : ℝ) :
    Integrable (supp (d:=d) e) μ := by
  apply Integrable.of_bound (supp_meas d e).aestronglyMeasurable (1+|e|)
  filter_upwards [] with u
  have hh:=supp_bounds e u
  rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith [abs_nonneg e],hh.2⟩

theorem supp_mean {d : ℕ} {μ : Measure (sphere d)} [IsProbabilityMeasure μ] (sp : SphericalProbability d μ) (e : ℝ) :
    E μ (supp e)=1 := by
  have hd := actual_moments sp
  have hf:=hd.nb_f.integrable_lift μ hd.mf
  unfold supp E
  rw [integral_add (integrable_const 1) (hf.const_mul e),integral_const_mul]
  change E μ (fun _=>1)+e*E μ f=1
  rw [E_const,hd.mean_f,mul_zero,add_zero]

#print axioms MF.actual_moments
#print axioms MF.supp_mean
#print axioms MF.supp_ae_nonconst
