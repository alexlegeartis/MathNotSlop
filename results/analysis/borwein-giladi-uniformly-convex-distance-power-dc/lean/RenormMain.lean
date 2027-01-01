import SmoothDistance
import Mathlib.Topology.MetricSpace.Antilipschitz
open Set Metric Filter Topology
open scoped ENNReal ContDiff NNReal
namespace BG
noncomputable section

section Scaling
variable {X : Type*} [AddCommGroup X] [Module ℝ X]
def scaled (N : X→ℝ) (r : ℝ) (x : X) := N x/r
lemma scaled_norm {N : X→ℝ} {r : ℝ} (hr : 0<r) (h : IsNormFn N) :
    IsNormFn (scaled N r) := by
  refine ⟨fun x=>div_nonneg (h.1 x) hr.le,?_ ,?_ ,?_⟩
  · intro x; unfold scaled
    rw [div_eq_zero_iff]; simp [hr.ne',h.2.1 x]
  · intro t x; unfold scaled; rw [h.2.2.1 t x]; ring
  · intro x y; unfold scaled
    rw [←add_div]; exact div_le_div_of_nonneg_right (h.2.2.2 x y) hr.le
lemma scaled_eq {N : X→ℝ} {r : ℝ} (hr : 0<r) (h : IsNormFn N) (x : X) :
    N (r⁻¹•x)=scaled N r x := by
  rw [h.2.2.1,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  unfold scaled; ring
lemma scale_uc {N : X→ℝ} {r : ℝ} (hr : 0<r) (h : IsNormFn N) (hc : UC_fn N) :
    UC_fn (scaled N r) := by
  intro ε he
  obtain ⟨δ,hδ,H⟩ := hc ε he
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy hd
  rw [←scaled_eq hr h] at hx hy hd
  have hh := H (r⁻¹•x) (r⁻¹•y) hx hy (by simpa [smul_sub] using hd)
  rw [←smul_add,smul_comm (1/2:ℝ) (r⁻¹),scaled_eq hr h] at hh
  exact hh
lemma scale_smooth {N : X→ℝ} {r : ℝ} (hr : 0<r) (h : IsNormFn N) (hc : SmoothFn N) :
    SmoothFn (scaled N r) := by
  intro ε he
  obtain ⟨δ,hδ,H⟩ := hc ε he
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy
  rw [←scaled_eq hr h] at hx hy
  have hh := H (r⁻¹•x) (r⁻¹•y) hx hy
  rwa [←smul_add,←smul_sub,scaled_eq hr h,scaled_eq hr h,scaled_eq hr h] at hh
end Scaling

variable (p : ℝ≥0∞) [Fact (1≤p)]
theorem renorm_isNorm (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) :
    IsNormFn (renorm p D g) := scaled_norm R_pos (raw_isNorm p hp D g)
theorem renorm_bounds (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (x : H) :
    ‖x‖/R≤renorm p D g x ∧ renorm p D g x≤4*‖x‖/R :=
  ⟨div_le_div_of_nonneg_right (raw_bounds p hp D g x).1 R_pos.le,
    div_le_div_of_nonneg_right (raw_bounds p hp D g x).2 R_pos.le⟩
theorem renorm_smooth (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) {x : H} (hx : x≠0) :
    ContDiffAt ℝ ∞ (renorm p D g) x := (raw_smooth p hp D g hx).div_const _
theorem renorm_uc (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) :
    UC_fn (renorm p D g) := scale_uc R_pos (raw_isNorm p hp D g) (raw_uc p hp D g)
theorem renorm_uniform_smooth (hp : 1<p.toReal) (D : MaxData) (g : Gaps p.toReal)
    (prior : AbsoluteSumInput) (aux : AuxiliaryLpSmoothInput) :
    SmoothFn (renorm p D g) :=
  scale_smooth R_pos (raw_isNorm p (by linarith) D g) (raw_uniform_smooth p hp D g prior aux)

/-- A type synonym with the same real vector operations as the actual ℓ². -/
def RH := H
instance : AddCommGroup RH := inferInstanceAs (AddCommGroup H)
instance : Module ℝ RH := inferInstanceAs (Module ℝ H)
def old (x : RH) : H := x
def new (x : H) : RH := x
lemma old_new (x : H) : old (new x)=x := rfl
lemma new_old (x : RH) : new (old x)=x := rfl
lemma old_add (x y : RH) : old (x+y)=old x+old y := rfl
lemma old_sub (x y : RH) : old (x-y)=old x-old y := rfl
lemma old_smul (t : ℝ) (x : RH) : old (t•x)=t•old x := rfl
lemma old_zero : old (0:RH)=0 := rfl

def normBundle (N : H→ℝ) (h : IsNormFn N) : AddGroupNorm RH where
  toFun x := N (old x)
  map_zero' := (h.2.1 0).2 rfl
  neg' x := by
    change N (-(old x))=N (old x)
    rw [←neg_one_smul ℝ (old x),h.2.2.1]; norm_num
  add_le' x y := h.2.2.2 (old x) (old y)
  eq_zero_of_map_eq_zero' x hx := (h.2.1 (old x)).1 hx

def groupBundle (N : H→ℝ) (h : IsNormFn N) : NormedAddCommGroup RH :=
  (normBundle N h).toNormedAddCommGroup
def spaceBundle (N : H→ℝ) (h : IsNormFn N) :
    letI : NormedAddCommGroup RH := groupBundle N h
    NormedSpace ℝ RH := by
  letI : NormedAddCommGroup RH := groupBundle N h
  refine { toModule := inferInstanceAs (Module ℝ RH), norm_smul_le := ?_ }
  intro a x
  change N (a•old x)≤‖a‖*N (old x)
  rw [h.2.2.1,Real.norm_eq_abs]
lemma normBundle_eq (N : H→ℝ) (h : IsNormFn N) (x : RH) :
    letI : NormedAddCommGroup RH := groupBundle N h
    ‖x‖=N (old x) := rfl

theorem actual_uc (N : H→ℝ) (h : IsNormFn N) (hc : UC_fn N) :
    letI : NormedAddCommGroup RH := groupBundle N h
    UniformConvexSpace RH := by
  letI : NormedAddCommGroup RH := groupBundle N h
  refine ⟨?_⟩
  intro ε he
  obtain ⟨δ,hδ,H⟩ := hc ε he
  refine ⟨2*δ,by positivity,?_⟩
  intro x hx y hy hxy
  change N (old x)=1 at hx
  change N (old y)=1 at hy
  change ε≤N (old x-old y) at hxy
  change N (old x+old y)≤2-2*δ
  have hh := H (old x) (old y) hx hy hxy
  rw [h.2.2.1,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))] at hh
  linarith
theorem actual_uniform_smooth (N : H→ℝ) (h : IsNormFn N) (hs : SmoothFn N) :
    letI : NormedAddCommGroup RH := groupBundle N h
    letI : NormedSpace ℝ RH := spaceBundle N h
    UniformSmooth RH := by
  letI : NormedAddCommGroup RH := groupBundle N h
  letI : NormedSpace ℝ RH := spaceBundle N h
  intro ε he
  obtain ⟨δ,hδ,H⟩ := hs ε he
  refine ⟨δ,hδ,?_⟩
  intro u v hu hv t ht htd
  change N (old u)=1 at hu
  change N (old v)=1 at hv
  have htv : N (t•old v)=t := by rw [h.2.2.1,abs_of_nonneg ht.le,hv,mul_one]
  have hh := H (old u) (t•old v) hu (by rw [htv]; exact htd)
  rw [htv] at hh
  exact hh

/-- Bi-Lipschitz comparison of the actual normed type with the usual Hilbert
    space; yields its completeness and identical topological notions. -/
theorem actual_complete (N : H→ℝ) (h : IsNormFn N) {r c : ℝ} (hr : 0<r) (hc : 0<c)
    (hl : ∀ x, ‖x‖/r≤N x) (hu : ∀ x, N x≤c*‖x‖) :
    letI : NormedAddCommGroup RH := groupBundle N h
    CompleteSpace RH ∧ Continuous old ∧ Continuous new := by
  letI : NormedAddCommGroup RH := groupBundle N h
  have hLip : LipschitzWith ⟨r,hr.le⟩ old := LipschitzWith.of_dist_le_mul fun x y=>by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖old x-old y‖≤r*N (old x-old y)
    linarith [(div_le_iff₀ hr).1 (hl (old x-old y))]
  have hAnti : AntilipschitzWith ⟨c,hc.le⟩ old := AntilipschitzWith.of_le_mul_dist fun x y=>by
    rw [dist_eq_norm,dist_eq_norm]
    exact hu _
  have hN : LipschitzWith ⟨c,hc.le⟩ new := LipschitzWith.of_dist_le_mul fun x y=>by
    rw [dist_eq_norm,dist_eq_norm]
    exact hu _
  have hs : Function.Surjective old := fun x=>⟨new x,rfl⟩
  exact ⟨(hAnti.isUniformInducing hLip.uniformContinuous).completeSpace (by rw [hs.range_eq]; exact isComplete_univ),
    hLip.continuous,hN.continuous⟩

end
end BG
