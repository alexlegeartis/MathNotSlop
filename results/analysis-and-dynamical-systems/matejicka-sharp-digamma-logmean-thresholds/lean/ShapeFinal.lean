import Signs
import Mathlib.Topology.Order.IntermediateValue
open Set Filter
namespace Matejicka
noncomputable section

lemma psi_cont (P : Known) {x : ℝ} (hx : 0 < x) : ContinuousAt psi x :=
  (psi_deriv P hx).continuousAt

lemma D_dilation_cont (P : Known) {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    ContinuousAt (fun a : ℝ => D a (a*r)/a) x := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hx' : 0 < x*r := mul_pos hx hr0
  have Hxa : x < x*r := by nlinarith
  have hh : Real.log (x*r)-Real.log x ≠ 0 :=
    (sub_pos.mpr (Real.log_lt_log hx Hxa)).ne'
  have ci : ContinuousAt (fun a : ℝ => a) x := continuousAt_id
  have cm : ContinuousAt (fun a : ℝ => a*r) x := ci.mul_const _
  have cl1 : ContinuousAt (fun a : ℝ => Real.log (a*r)) x :=
    (Real.continuousAt_log hx'.ne').comp_of_eq cm rfl
  have cl2 : ContinuousAt (fun a : ℝ => Real.log a) x := Real.continuousAt_log hx.ne'
  have cq : ContinuousAt (fun a : ℝ => L a (a*r)) x := by
    unfold L
    exact (cm.sub ci).div (cl1.sub cl2) hh
  have cs : ContinuousAt (fun a : ℝ => Real.sqrt (a*(a*r))) x :=
    Real.continuous_sqrt.continuousAt.comp (ci.mul cm)
  have cp1 : ContinuousAt (fun a : ℝ => psi a) x := psi_cont P hx
  have cp2 : ContinuousAt (fun a : ℝ => psi (a*r)) x :=
    (psi_cont P hx').comp_of_eq cm rfl
  have cp3 : ContinuousAt (fun a : ℝ => psi (Real.sqrt (a*(a*r)))) x :=
    (psi_cont P (Real.sqrt_pos.mpr (mul_pos hx hx'))).comp_of_eq cs rfl
  unfold D
  exact (((cm.sub cq).mul cp2).add ((cq.sub ci).mul cp1) |>.sub ((cm.sub ci).mul cp3)).div ci hx.ne'

/-- Exactly one zero under fixed-ratio multiplicative dilation, with
strict sign on both sides. The monotonicity of D/a is the precisely
credited result of Alzer--Kwong, Section 3 (2023). -/
theorem one_crossing (P : Known) {c : ℝ} (l : LowerCutoff c) (u : UpperCutoff c)
    {r : ℝ} (hr : 1 < r) :
    ∃ z : ℝ, 0 < z ∧ D z (z*r)=0 ∧
      (∀ a : ℝ, 0 < a → a < z → D a (a*r) < 0) ∧
      (∀ a : ℝ, z < a → 0 < D a (a*r)) ∧
      (∀ a : ℝ, 0 < a → D a (a*r)=0 → a=z) := by
  let f (a : ℝ):=D a (a*r)/a
  let a₀:=c/r
  have ha₀ : 0 < a₀ := div_pos l.1 (zero_lt_one.trans hr)
  have h₀ : a₀*r=c := div_mul_cancel₀ _ (zero_lt_one.trans hr).ne'
  have ha₁ : a₀ < c := (div_lt_iff₀ (zero_lt_one.trans hr)).mpr (by nlinarith [l.1])
  have A : f a₀ < 0 := by
    unfold f
    rw [h₀]
    exact div_neg_of_neg_of_pos (l.2 a₀ c ha₀ ha₁ le_rfl) ha₀
  have B : 0 < f c := div_pos (u.2 c (c*r) le_rfl (by nlinarith [l.1])) l.1
  have cf : ContinuousOn f (Icc a₀ c) := by
    intro x hx
    exact (D_dilation_cont P hr (ha₀.trans_le hx.1)).continuousWithinAt
  have C : (0:ℝ) ∈ f '' Icc a₀ c :=
    intermediate_value_Icc ha₁.le cf ⟨A.le,B.le⟩
  obtain ⟨z,hz,hfz⟩:=C
  have hz0 : 0 < z := ha₀.trans_le hz.1
  have h0 : D z (z*r)=0 := by
    have H := (div_eq_zero_iff.mp hfz)
    exact H.resolve_right hz0.ne'
  have hm := P.dilation r hr
  refine ⟨z,hz0,h0,?_,?_,?_⟩
  · intro a ha haz
    have H := hm (mem_Ioi.mpr ha) (mem_Ioi.mpr hz0) haz
    change f a < f z at H
    rw [hfz] at H
    exact (div_lt_iff₀ ha).mp H |>.trans_le (by simp)
  · intro a hza
    have ha := hz0.trans hza
    have H := hm (mem_Ioi.mpr hz0) (mem_Ioi.mpr ha) hza
    change f z < f a at H
    rw [hfz] at H
    have E := (lt_div_iff₀ ha).mp H
    simpa using E
  · intro a ha h
    have H : f a=f z := by rw [hfz]; simp [f,h]
    exact hm.injOn ha hz0 H

end
end Matejicka
