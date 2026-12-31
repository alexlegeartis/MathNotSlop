import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace JTZ
open Set Filter Metric
open scoped Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def q (x : H) : ℝ := ‖x‖^2
def quad (T : H →L[ℝ] H) (x : H) : ℝ := ⟪T x,x⟫

@[simp] theorem quad_zero (T : H →L[ℝ] H) : quad T 0=0 := by simp [quad]
@[simp] theorem quad_smul (T : H →L[ℝ] H) (r : ℝ) (x : H) :
    quad T (r • x)=r^2*quad T x := by
  simp only [quad, map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem quad_add (T : H →L[ℝ] H) (hT : T.IsSymmetric) (x y : H) :
    quad T (x+y)=quad T x+2*⟪T x,y⟫+quad T y := by
  have he : ⟪T y,x⟫=⟪T x,y⟫ := by
    rw [real_inner_comm x (T y)]
    exact (hT x y).symm
  simp only [quad,map_add,inner_add_left,inner_add_right,he]
  ring

theorem quad_add_smul (T : H →L[ℝ] H) (hT : T.IsSymmetric) (x y : H) (r : ℝ) :
    quad T (x+r • y)=quad T x+2*r*⟪T x,y⟫+r^2*quad T y := by
  rw [quad_add T hT,quad_smul,real_inner_smul_right]
  ring

theorem quad_sub (T : H →L[ℝ] H) (hT : T.IsSymmetric) (x y : H) :
    quad T (x-y)=quad T x-2*⟪T x,y⟫+quad T y := by
  simpa [sub_eq_add_neg,neg_one_smul] using quad_add_smul T hT x y (-1)

theorem quad_mix (T : H →L[ℝ] H) (hT : T.IsSymmetric) (x y : H) (t : ℝ) :
    quad T ((1-t) • x+t • y) =
      (1-t)*quad T x+t*quad T y-t*(1-t)*quad T (x-y) := by
  rw [quad_add T hT,quad_smul,quad_smul,quad_sub T hT]
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Kernel equality for a positive symmetric quadratic form. -/
theorem quad_eq_zero_imp (T : H →L[ℝ] H) (hs : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ quad T x) {x : H} (hx : quad T x=0) : T x=0 := by
  let y := T x
  let b := ⟪T x,y⟫
  let d := quad T y
  have hd : 0 ≤ d := hp y
  by_contra hn
  have hb : 0 < b := by
    change 0 < ⟪T x,T x⟫
    rw [real_inner_self_eq_norm_sq]
    positivity
  have hden : 0 < d+1 := by linarith
  let r := -b/(d+1)
  have H := hp (x+r • y)
  rw [quad_add_smul T hs,hx] at H
  change 0 ≤ 0+2*r*b+r^2*d at H
  have he : (0+2*r*b+r^2*d)*(d+1)^2= -b^2*(d+2) := by
    dsimp [r]
    field_simp [ne_of_gt hden]
    <;> ring
  have H' := mul_nonneg H (sq_nonneg (d+1))
  rw [he] at H'
  have Hneg : 0 < b^2*(d+2) := mul_pos (sq_pos_of_pos hb) (by linarith)
  linarith

/-- All operator hypotheses in the stated spectral theorem.
The positive top norm and nonempty ellipsoid are implicit in the question;
the main result is on nonzero real Hilbert spaces. -/
structure Data (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  A : H →L[ℝ] H
  c : ℝ
  M : ℝ
  cpos : 0 < c
  Mpos : 0 < M
  top_norm : M=‖A‖
  symm : A.IsSymmetric
  lower : ∀ x, c*q x ≤ quad A x
  upper : ∀ x, quad A x ≤ M*q x

namespace Data
variable (d : Data H)

def S : Set H := {x | quad d.A x=1}
def K : Set H := {x | quad d.A x≤1}
def B : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - d.M⁻¹ • d.A
def F (x : H) : ℝ := 1/d.M+quad d.B x
def NoTopEigen : Prop := ∀ x : H, d.A x=d.M • x → x=0
def obj (p z : H) : ℝ := ⟪p,z⟫-d.F z
def MaxAt (p z : H) : Prop := z∈d.K ∧ ∀ w∈d.K, d.obj p w≤d.obj p z

theorem Qnonneg (x : H) : 0 ≤ quad d.A x :=
  (mul_nonneg d.cpos.le (sq_nonneg ‖x‖)).trans (d.lower x)

theorem B_apply (x : H) : d.B x=x-d.M⁻¹ • d.A x := by simp [B]

theorem B_symm : d.B.IsSymmetric := by
  intro x y
  change ⟪d.B x,y⟫=⟪x,d.B y⟫
  rw [d.B_apply,d.B_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  have h : ⟪d.A x,y⟫=⟪x,d.A y⟫ := d.symm x y
  rw [h]

theorem quad_B (x : H) : quad d.B x=q x-quad d.A x/d.M := by
  rw [quad,d.B_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,q,quad]
  ring

theorem B_nonneg (x : H) : 0 ≤ quad d.B x := by
  rw [d.quad_B]
  have h : quad d.A x/d.M ≤ q x := (div_le_iff₀ d.Mpos).2 (by simpa [mul_comm] using d.upper x)
  linarith

theorem B_zero_iff (x : H) : d.B x=0 ↔ d.A x=d.M • x := by
  rw [d.B_apply,sub_eq_zero]
  constructor
  · intro h
    calc
      d.A x=(d.M*d.M⁻¹) • d.A x := by rw [mul_inv_cancel₀ d.Mpos.ne',one_smul]
      _=d.M • x := by rw [mul_smul,←h]
  · intro h
    rw [h,smul_smul,inv_mul_cancel₀ d.Mpos.ne',one_smul]

theorem B_pos (hne : d.NoTopEigen) {x : H} (hx : x≠0) : 0 < quad d.B x := by
  by_contra! h
  have he : quad d.B x=0 := le_antisymm h (d.B_nonneg x)
  exact hx (hne x ((d.B_zero_iff x).mp (quad_eq_zero_imp d.B d.B_symm d.B_nonneg he)))

theorem F_formula (x : H) : d.F x=q x+(1-quad d.A x)/d.M := by
  rw [F,d.quad_B]
  ring

theorem F_on_S {z : H} (hz : z∈d.S) : d.F z=q z := by
  have h : quad d.A z=1 := hz
  rw [d.F_formula,h,sub_self,zero_div,add_zero]

theorem S_subset_K : d.S⊆d.K := fun z hz => (show quad d.A z=1 from hz).le
theorem zero_mem_K : (0:H)∈d.K := by simp [K]

theorem norm_bound_K {z : H} (hz : z∈d.K) : ‖z‖ ≤ 1+1/d.c := by
  have h := (d.lower z).trans (show quad d.A z≤1 from hz)
  have hc : 0 < d.c := d.cpos
  have hs : ‖z‖^2 ≤ 1/d.c := (le_div_iff₀ hc).2 (by simpa [q,mul_comm] using h)
  have hC : 0 < 1/d.c := one_div_pos.mpr hc
  by_contra! hlt
  nlinarith [norm_nonneg z,sq_nonneg (‖z‖-1)]

theorem convex_K : Convex ℝ d.K := by
  intro x hx y hy a b ha hb hab
  have hx' : quad d.A x≤1 := hx
  have hy' : quad d.A y≤1 := hy
  have haEq : a=1-b := by linarith
  rw [haEq]
  change quad d.A ((1-b) • x+b • y)≤1
  rw [quad_mix d.A d.symm]
  have h1 := mul_le_mul_of_nonneg_left hx' (show 0≤1-b by linarith)
  have h2 := mul_le_mul_of_nonneg_left hy' hb
  have h3 := mul_nonneg (mul_nonneg hb (show 0≤1-b by linarith)) (d.Qnonneg (x-y))
  linarith

theorem Qcontinuous : Continuous (quad d.A) :=
  continuous_inner.comp (d.A.continuous.prodMk continuous_id)

theorem closed_S : IsClosed d.S := isClosed_eq d.Qcontinuous continuous_const

theorem noTop_iff_B_inj : d.NoTopEigen ↔ ∀ x : H, d.B x=0 → x=0 := by
  simp only [NoTopEigen,d.B_zero_iff]

/-- Every positive symmetric operator has unit approximate top Rayleigh vectors;
Mathlib proves norm_eq_iSup_rayleighQuotient. No spectral theorem input. -/
theorem unit_rayleigh_exists (ε : ℝ) (hε : 0 < ε) :
    ∃ u : H, ‖u‖=1 ∧ d.M-ε<quad d.A u := by
  let e := min ε (d.M/2)
  have he : 0 < e := lt_min hε (by linarith [d.Mpos])
  have heM : e≤d.M/2 := min_le_right _ _
  have hlt : d.M-e < ⨆ x : H, |d.A.rayleighQuotient x| := by
    rw [←d.A.norm_eq_iSup_rayleighQuotient d.symm,←d.top_norm]
    linarith
  obtain ⟨x,hx⟩ := (lt_ciSup_iff d.A.bddAbove_rayleighQuotient).mp hlt
  have hquot : d.A.rayleighQuotient x=quad d.A x/‖x‖^2 := by
    simp [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,quad]
  have hqnon : 0 ≤ d.A.rayleighQuotient x := by rw [hquot]; exact div_nonneg (d.Qnonneg x) (sq_nonneg _)
  rw [abs_of_nonneg hqnon] at hx
  have hx0 : x≠0 := by
    intro h
    subst x
    simp at hx
    linarith [d.Mpos]
  let u := ‖x‖⁻¹ • x
  have hnorm : ‖u‖=1 := by
    simp [u,norm_smul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),norm_ne_zero_iff.mpr hx0]
  have hu : d.A.rayleighQuotient u=d.A.rayleighQuotient x :=
    d.A.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hx0))
  have hqu : d.A.rayleighQuotient u=quad d.A u := by
    simp [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,quad,hnorm]
  refine ⟨u,hnorm,?_⟩
  rw [←hqu,hu]
  linarith [min_le_left ε (d.M/2)]

theorem exists_unit_sequence :
    ∃ u : ℕ→H, (∀ n, ‖u n‖=1) ∧ Tendsto (fun n => quad d.A (u n)) atTop (𝓝 d.M) := by
  choose u hnorm hlt using (fun n : ℕ => d.unit_rayleigh_exists (1/((n:ℝ)+1)) (by positivity))
  refine ⟨u,hnorm,?_⟩
  have hl : Tendsto (fun n : ℕ => d.M-1/((n:ℝ)+1)) atTop (𝓝 d.M) := by
    simpa using (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (hlt n).le) (fun n => by simpa [q,hnorm n] using d.upper (u n))

include d in
theorem nonzero_vector : ∃ v : H, v≠0 := by
  obtain ⟨u,hu,_⟩ := d.unit_rayleigh_exists 1 zero_lt_one
  exact ⟨u,by intro h; simp [h] at hu⟩

theorem nonempty_S : d.S.Nonempty := by
  obtain ⟨v,hv⟩ := d.nonzero_vector
  have hq : 0 < quad d.A v := (mul_pos d.cpos (by unfold q; positivity)).trans_le (d.lower v)
  let s := (Real.sqrt (quad d.A v))⁻¹ • v
  refine ⟨s,?_⟩
  change quad d.A s=1
  rw [show s=(Real.sqrt (quad d.A v))⁻¹ • v by rfl,quad_smul]
  have hs := Real.sq_sqrt hq.le
  have hn := Real.sqrt_ne_zero'.mpr hq
  field_simp [hn]
  nlinarith

theorem bound_S : ∀ z∈d.S, ‖z‖≤1+1/d.c := fun z hz => d.norm_bound_K (d.S_subset_K hz)

theorem zero_not_S : (0:H)∉d.S := by simp [S]

theorem neg_mem_S {z : H} (hz : z∈d.S) : -z∈d.S := by
  change quad d.A (-z)=1
  simpa [neg_one_smul,show (-1:ℝ)^2=1 by norm_num] using calc
    quad d.A ((-1:ℝ) • z)=(-1:ℝ)^2*quad d.A z := quad_smul d.A _ z
    _=1 := by rw [show quad d.A z=1 from hz]; norm_num

theorem nonconvex_S : ¬ Convex ℝ d.S := by
  intro hc
  obtain ⟨s,hs⟩ := d.nonempty_S
  have h := hc hs (d.neg_mem_S hs) (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  have he : (1/2:ℝ) • s+(1/2:ℝ) • (-s)=0 := by simp
  rw [he] at h
  exact d.zero_not_S h

end Data

/-- Weak sequential convergence, equivalently convergence against every
continuous linear functional by the real Hilbert Riesz theorem. -/
def WeakTends (u : ℕ→H) (x : H) : Prop :=
  ∀ v : H, Tendsto (fun n => ⟪v,u n⟫) atTop (𝓝 ⟪v,x⟫)

/-- Classical weak sequential compactness of bounded sequences in Hilbert
space (reflexivity + Eberlein–Šmulian). This is the only weak compactness input,
stated generically, not for the ellipsoid or its optimizer. -/
def WeakCompactness (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop :=
  ∀ (u : ℕ→H) (C : ℝ), (∀ n, ‖u n‖≤C) →
    ∃ (φ : ℕ→ℕ) (x : H), StrictMono φ ∧ WeakTends (u∘φ) x

theorem weak_subseq {u : ℕ→H} {x : H} (hu : WeakTends u x) {φ : ℕ→ℕ} (hφ : StrictMono φ) :
    WeakTends (u∘φ) x := fun v => (hu v).comp hφ.tendsto_atTop

/-- Positive symmetric quadratic forms are weakly lower semicontinuous,
in the exact sequential form needed for the proof. -/
theorem weak_quad_lower (T : H→L[ℝ] H) (hT : T.IsSymmetric)
    (hp : ∀ x,0≤quad T x) {u : ℕ→H} {x : H} (hu : WeakTends u x)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, quad T x-ε ≤ quad T (u n) := by
  have h := hu (T x)
  have H := (tendsto_order.1 h).1 (⟪T x,x⟫-ε/2) (by linarith)
  filter_upwards [H] with n hn
  have Hq := hp (u n-x)
  rw [quad_sub T hT] at Hq
  have hswap : ⟪T (u n),x⟫=⟪T x,u n⟫ := by
    rw [real_inner_comm x (T (u n))]
    exact (hT x (u n)).symm
  rw [hswap] at Hq
  unfold quad at *
  linarith

theorem weak_quad_closed_le (T : H→L[ℝ] H) (hT : T.IsSymmetric)
    (hp : ∀ x,0≤quad T x) {u : ℕ→H} {x : H} (hu : WeakTends u x)
    {C : ℝ} (hC : ∀ n,quad T (u n)≤C) : quad T x≤C := by
  by_contra! h
  have he : 0 < (quad T x-C)/2 := by linarith
  have hev := weak_quad_lower T hT hp hu _ he
  obtain ⟨n,hn⟩ := hev.exists
  linarith [hC n]

#print axioms quad_eq_zero_imp
#print axioms Data.unit_rayleigh_exists
#print axioms Data.exists_unit_sequence
#print axioms Data.nonconvex_S
#print axioms weak_quad_lower
end JTZ
