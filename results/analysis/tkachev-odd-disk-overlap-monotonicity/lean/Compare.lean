import Core
import SignCross
open Set MeasureTheory
namespace Tk
noncomputable section
variable {a b c d X Y : ℝ}
def wr267 (A : Sol a c X) (B : Sol b d Y) (s : ℝ) :=
  s^3*A.p s * B.v s - A.v s * (s^3*B.p s)
def dw267 (A : Sol a c X) (B : Sol b d Y) (s : ℝ) :=
  s^3 * (pot b d s - pot a c s) * A.v s * B.v s
def rr267 (A : Sol a c X) (B : Sol b d Y) (s : ℝ) :=
  A.v s / B.v s * ((1-b*s^2)/(1-a*s^2))
lemma dwr267 (A : Sol a c X) (B : Sol b d Y) {s : ℝ}
    (x : s ∈ Ioo 0 X) (y : s ∈ Ioo 0 Y) :
    HasDerivAt (wr267 A B) (dw267 A B s) s := by
  have h := ((A.flux_deriv x).mul (B.dv s)).sub ((A.dv s).mul (B.flux_deriv y))
  rw [show dw267 A B s = (-s^3*pot a c s*A.v s)*B.v s + s^3*A.p s*B.p s -
    (A.p s*(s^3*B.p s) + A.v s*(-s^3*pot b d s*B.v s)) by unfold dw267; ring]
  exact h
lemma ratio267 (A : Sol a c X) (B : Sol b d Y) (xy : Y ≤ X) (hab : b < a)
    (hw : ∀ s ∈ Ioo 0 Y, 0 ≤ wr267 A B s) : MonotoneOn (rr267 A B) (Ioo 0 Y) := by
  have hr (s : ℝ) (hs : s ∈ Ioo 0 Y) :
      HasDerivAt (fun t => A.v t/B.v t) ((A.p s*B.v s-A.v s*B.p s)/(B.v s)^2) s :=
    (A.dv s).div (B.dv s) (B.pos s hs).ne'
  intro u hu v hv h
  have sub : Icc u v ⊆ Ioo 0 Y := fun _ hx => ⟨hu.1.trans_le hx.1,hx.2.trans_lt hv.2⟩
  have hl : A.v u / B.v u ≤ A.v v / B.v v := by
    refine TkScalar.rise (f := fun t => A.v t / B.v t)
      (g := fun s => (A.p s*B.v s-A.v s*B.p s)/(B.v s)^2) h
      (fun s hs => (hr s (sub hs)).continuousAt.continuousWithinAt)
      (fun s hs => hr s (sub (Ioo_subset_Icc_self hs))) ?_
    intro s hs
    have y := sub (Ioo_subset_Icc_self hs)
    apply div_nonneg _ (sq_nonneg _)
    apply nonneg_of_mul_nonneg_right _ (pow_pos y.1 3)
    have w := hw s y
    unfold wr267 at w
    linarith only [w]
  have ux : u ∈ Icc 0 X := ⟨hu.1.le,hu.2.le.trans xy⟩
  have vx : v ∈ Icc 0 X := ⟨hv.1.le,hv.2.le.trans xy⟩
  have hq : (1-b*u^2)/(1-a*u^2) ≤ (1-b*v^2)/(1-a*v^2) := by
    rw [div_le_div_iff₀ (A.den_pos ux) (A.den_pos vx)]
    linarith only [mul_nonneg (sub_nonneg.mpr hab.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ hu.1.le h 2))]
  exact mul_le_mul hl hq (div_pos (B.den_pos (Ioo_subset_Icc_self hu)) (A.den_pos ux)).le
    (div_nonneg (A.v_nonneg vx) (B.pos _ hv).le)
set_option maxHeartbeats 900000 in
lemma compare_roots (A : Sol a c X) (B : Sol b d Y) (hab : b<a) (hcd : c<d)
    (hk : 0<a*d-b*c) (ht : (d-c)/(a*d-b*c)<49/108) (hY : 7/6<Y)
    (mom : (Y^2/3)*(∫ s in 0..Y,weight b B.v s) ≤ ∫ s in 0..Y,s^2*weight b B.v s)
    (mass : 0 < ∫ s in 0..Y,weight b B.v s) : X<Y := by
  by_contra! xy
  let z := Real.sqrt ((d-c)/(a*d-b*c))
  have hp := div_pos (sub_pos.mpr hcd) hk
  have hz : z^2 = (d-c)/(a*d-b*c) := Real.sq_sqrt hp.le
  have hz0 : 0 < z := Real.sqrt_pos.mpr hp
  have hzY : z < Y := by nlinarith
  have incl : Icc 0 Y ⊆ Icc 0 X := Icc_subset_Icc_right xy
  have wc : Continuous (wr267 A B) := by
    exact (((continuous_id.pow 3).mul A.cp).mul B.cv).sub
      (A.cv.mul ((continuous_id.pow 3).mul B.cp))
  have we : 0 ≤ wr267 A B Y := by
    unfold wr267
    rw [B.root,mul_zero,zero_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (A.v_nonneg ⟨B.hs.le,xy⟩)
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg B.hs.le _) (B.p_neg B.hs le_rfl).le))
  have dc : ContinuousOn (dw267 A B) (Icc 0 Y) :=
    (((continuousOn_id.pow 3).mul (B.pot_cont.sub (A.pot_cont.mono incl))).mul
      A.cv.continuousOn).mul B.cv.continuousOn
  refine TkScalar.contradiction (W := wr267 A B) (D := dw267 A B) (R := rr267 A B)
    (w := weight b B.v) B.hs (show z ∈ Ioo 0 Y from ⟨hz0,hzY⟩) hk wc
    (by simp [wr267]) we (fun s hs => dwr267 A B ⟨hs.1,hs.2.trans_le xy⟩ hs)
    (dc.intervalIntegrable_of_Icc B.hs.le) (B.weight_cont.intervalIntegrable_of_Icc B.hs.le)
    (((continuousOn_id.pow 2).mul B.weight_cont).intervalIntegrable_of_Icc B.hs.le)
    ?_ ?_ (ratio267 A B xy hab) ?_
  · intro s hs
    have h1 := (A.den_pos (incl (Ioo_subset_Icc_self hs))).ne'
    have h2 := (B.den_pos (Ioo_subset_Icc_self hs)).ne'
    have h3 := (B.pos s hs).ne'
    have h4 := hk.ne'
    unfold dw267 pot rr267 weight
    have eq : (a*d-b*c)*z^2 = d-c := by rw [hz,mul_div_cancel₀ _ h4]
    have alg (A₁ B₁ k : ℝ) (pA : A₁ ≠ 0) (pB : B₁ ≠ 0)
        (e : d*A₁ - c*B₁ = k*(z^2-s^2)) :
        s^3 * (d/B₁ - c/A₁) * A.v s * B.v s =
          k * (A.v s/B.v s * (B₁/A₁)) *
            (z^2*(s^3*B.v s^2/B₁^2) - s^2*(s^3*B.v s^2/B₁^2)) := by
      have ed : d/B₁ - c/A₁ = (d*A₁-c*B₁)/(B₁*A₁) := by field_simp <;> ring
      rw [ed,e,← sub_mul (z^2) (s^2)]
      field_simp [pA,pB,h3]
      <;> ring
    exact alg _ _ _ h1 h2 (by linarith only [eq])
  · intro s hs
    exact ⟨mul_pos (div_pos (A.pos s ⟨hs.1,hs.2.trans_le xy⟩) (B.pos s hs))
      (div_pos (B.den_pos (Ioo_subset_Icc_self hs)) (A.den_pos (incl (Ioo_subset_Icc_self hs)))),
      (B.weight_pos hs).le⟩
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by nlinarith : z^2 < Y^2/3) mass) mom
end
end Tk
