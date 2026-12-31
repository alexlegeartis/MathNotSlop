import Geometry
import SphereMean
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Measure
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators

theorem norm2_smul {d : ℕ} (a : ℝ) (x : V d) : norm2 (a•x)=a^2*norm2 x := by
  unfold norm2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.smul_apply,smul_eq_mul]; ring
theorem norm2_zero {d : ℕ} {x : V d} (hx : norm2 x=0) : x=0 := by
  funext j
  have hh:=sq_coord_le x j
  rw [hx] at hh
  change x j=0
  nlinarith
theorem dot_bound_norm {d : ℕ} (u : sphere d) (x : V d) : dot u.1 x≤Real.sqrt (norm2 x) := by
  by_cases hx : norm2 x=0
  · rw [norm2_zero hx,dot_zero]
    positivity
  · have hp := lt_of_le_of_ne (norm2_nonneg x) (Ne.symm hx)
    let r:=Real.sqrt (norm2 x)
    have hr:0<r := Real.sqrt_pos.2 hp
    have hrsq : r^2=norm2 x := Real.sq_sqrt hp.le
    let w : sphere d := ⟨r⁻¹•x,by rw [norm2_smul,←hrsq]; field_simp⟩
    have hh := dot_unit_le u w
    change dot u.1 (r⁻¹•x)≤1 at hh
    rw [dot_smul] at hh
    have h1:=mul_le_mul_of_nonneg_left hh hr.le
    have h2 : r*(r⁻¹*dot u.1 x)=dot u.1 x := by rw [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    rw [h2,mul_one] at h1
    exact h1

theorem ball_eq {d : ℕ} (x : V d) : x∈K d 0 ↔ norm2 x≤1 := by
  constructor
  · intro hx
    by_cases hn : norm2 x=0
    · simp [hn]
    · have hp:=lt_of_le_of_ne (norm2_nonneg x) (Ne.symm hn)
      let r:=Real.sqrt (norm2 x)
      have hr:0<r := Real.sqrt_pos.2 hp
      have hrsq : r^2=norm2 x := Real.sq_sqrt hp.le
      let w : sphere d := ⟨r⁻¹•x, by rw [norm2_smul,←hrsq]; field_simp⟩
      have hh := hx w
      change dot (r⁻¹•x) x≤1+0*f w at hh
      rw [dot_comm (r⁻¹•x) x,dot_smul,dot_self,←hrsq] at hh
      have hEq : r⁻¹*r^2=r := by field_simp
      rw [hEq,zero_mul,add_zero] at hh
      rw [←hrsq]
      nlinarith [sq_nonneg r]
  · intro hx u
    have hr := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_one] at hr
    simpa [supp] using (dot_bound_norm u x).trans hr

theorem near_ball {d : ℕ} {e : ℝ} (he : |e|<1/3) :
    (∀ x∈K d 0,(1- |e|)•x∈K d e) ∧ (∀x∈K d e,(1+|e|)⁻¹•x∈K d 0) := by
  constructor
  · intro x hx u
    rw [dot_smul]
    have h0 := hx u
    simp [supp] at h0
    have hh:=mul_le_mul_of_nonneg_left h0 (by linarith : 0≤1- |e|)
    linarith [(supp_bounds e u).1]
  · intro x hx u
    rw [dot_smul]
    have hp : 0<1+|e| := by positivity
    have hh:=(hx u).trans (supp_bounds e u).2
    have h1:=mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le)
    rw [inv_mul_cancel₀ hp.ne'] at h1
    simpa [supp] using h1

theorem near_ball_distance {d : ℕ} {e : ℝ} (he : |e|<1/3) :
    (∀ x∈K d 0,∃y∈K d e,norm2 (x-y)≤e^2) ∧
    (∀ x∈K d e,∃y∈K d 0,norm2 (x-y)≤e^2) := by
  have h := near_ball (d:=d) he
  constructor
  · intro x hx
    refine ⟨(1- |e|)•x,h.1 x hx,?_⟩
    have hh : x-(1- |e|)•x=|e| • x := by
      funext j; simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [hh,norm2_smul,sq_abs]
    have hn: norm2 x≤1 := (ball_eq x).1 hx
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg e)]
  · intro x hx
    let y:=(1+|e|)⁻¹•x
    have hy:=h.2 x hx
    refine ⟨y,hy,?_⟩
    have hp : 1+|e|≠0 := by positivity
    have heq : x=(1+|e|)•y := by
      unfold y; rw [smul_smul,mul_inv_cancel₀ hp,one_smul]
    have hh : x-y=|e| • y := by
      rw [heq]
      funext j
      simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [hh,norm2_smul,sq_abs]
    have hn: norm2 y≤1 := (ball_eq y).1 hy
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg e)]

-- A ball at arbitrary centre c and radius r has support r + dot(u,c).
def BallSupport {d : ℕ} (H : sphere d→ℝ) : Prop := ∃ r : ℝ, ∃ c : V d,0<r ∧ ∀ u,H u=r+dot u.1 c
theorem supp_not_ball {d : ℕ} {e : ℝ} (he : e≠0) : ¬ BallSupport (supp (d:=d) e) := by
  rintro ⟨r,c,hr,h⟩
  have hconst : ∀ u : sphere d, supp e u=r := by
    intro u
    have hp := h u
    have hm := h (negU u)
    change 1+e*f0 (-u.1)=r+dot (-u.1) c at hm
    rw [f_even,dot_comm (-u.1) c,dot_neg,dot_comm c u.1] at hm
    unfold supp f at hp ⊢
    linarith
  have h0:=hconst (U 0)
  have h1:=hconst (U 1)
  change 1+e*f0 (basis (d:=d) 0)=r at h0
  change 1+e*f0 (basis (d:=d) 1)=r at h1
  rw [f_basis_zero] at h0
  rw [f_basis_one] at h1
  exact he (by linarith)

-- Centroid zero is verified by integrating the odd coordinate against the
-- actual product Lebesgue measure, restricted to a symmetric compact body.
def CentroidZero {d : ℕ} (S : Set (V d)) : Prop :=
  ∀ j : Fin (d+2), ∫ x in S, x j ∂(volume : Measure (V d))=0
theorem K_centroid {d : ℕ} (e : ℝ) : CentroidZero (K d e) := by
  intro j
  let J : V d→ℝ := (K d e).indicator (fun x=>x j)
  have he : ∀x : V d,J (-x)=-J x := by
    intro x
    have heq : -x∈K d e ↔ x∈K d e :=
      ⟨fun hx=>by simpa using K_symm hx,K_symm⟩
    by_cases hx : x∈K d e
    · simp [J,indicator_of_mem hx,indicator_of_mem (heq.2 hx),Pi.neg_apply]
    · simp [J,indicator_of_notMem hx,indicator_of_notMem (fun h=>hx (heq.1 h))]
  have mp : MeasurePreserving (fun x : V d=>-x) (volume : Measure (V d)) volume :=
    Measure.measurePreserving_neg _
  have hh:=mp.integral_comp (Homeomorph.neg (V d)).measurableEmbedding J
  simp only [he,integral_neg] at hh
  change (∫ x in K d e, x j ∂(volume : Measure (V d)))=0
  rw [←integral_indicator (K_closed d e).measurableSet]
  change (∫ x, J x)=0
  linarith

#print axioms MF.ball_eq
#print axioms MF.near_ball_distance
#print axioms MF.supp_not_ball
#print axioms MF.K_centroid
