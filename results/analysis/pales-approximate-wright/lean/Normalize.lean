import Rotation
namespace Pales
open Set
def chord (f : ℝ → ℝ) (a b u : ℝ) :=
  f (a+u*(b-a))-((1-u)*f a+u*f b)
theorem inside {a b u : ℝ} (hab : a ≤ b) (hu : u ∈ Icc (0:ℝ) 1) :
    a+u*(b-a) ∈ Icc a b := by
  have hd : 0 ≤ b-a := sub_nonneg.mpr hab
  exact ⟨by nlinarith [mul_nonneg hu.1 hd],by nlinarith [mul_le_mul_of_nonneg_right hu.2 hd]⟩
theorem chord_zero f a b : chord f a b 0 = 0 := by simp [chord]
theorem chord_one f a b : chord f a b 1 = 0 := by
  unfold chord
  rw [show a+(1:ℝ)*(b-a)=b by ring]
  ring
theorem chord_wright {I ε δ f a b} (hW : Wright I ε δ f)
    (hab : a < b) (hs : Icc a b ⊆ I) :
    Wright (Icc 0 1) (ε*(b-a)) δ (chord f a b) := by
  intro u hu v hv t ht
  have H := hW (a+u*(b-a)) (hs (inside hab.le hu))
    (a+v*(b-a)) (hs (inside hab.le hv)) t ht
  have h1 : t*(a+u*(b-a))+(1-t)*(a+v*(b-a)) = a+(t*u+(1-t)*v)*(b-a) := by ring
  have h2 : (1-t)*(a+u*(b-a))+t*(a+v*(b-a)) = a+((1-t)*u+t*v)*(b-a) := by ring
  have h3 : |(a+u*(b-a))-(a+v*(b-a))| = (b-a)*|u-v| := by
    rw [show (a+u*(b-a))-(a+v*(b-a)) = (b-a)*(u-v) by ring,abs_mul,abs_of_pos (sub_pos.mpr hab)]
  rw [h1,h2,h3] at H
  unfold chord
  linarith only [H]
theorem chord_bounded {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hB : BoundedOn (Icc a b) f) : BoundedOn (Icc 0 1) (chord f a b) := by
  obtain ⟨M,hM⟩ := hB
  refine ⟨M+|f a|+|f b|,fun u hu => ?_⟩
  have hUf : |f (a+u*(b-a))| ≤ M := hM _ (inside hab hu)
  have hA : |(1-u)*f a| ≤ |f a| := by
    rw [abs_mul,abs_of_nonneg (by linarith [hu.2])]
    simpa using mul_le_mul_of_nonneg_right (show 1-u ≤ 1 by linarith [hu.1]) (abs_nonneg (f a))
  have hB : |u*f b| ≤ |f b| := by
    rw [abs_mul,abs_of_nonneg hu.1]
    simpa using mul_le_mul_of_nonneg_right hu.2 (abs_nonneg (f b))
  unfold chord
  have H := abs_add_le (f (a+u*(b-a))) (-((1-u)*f a+u*f b))
  rw [← sub_eq_add_neg, abs_neg] at H
  exact H.trans (by linarith [abs_add_le ((1-u)*f a) (u*f b)])
theorem ordered_pair {I ε δ f} (hC : Convex ℝ I)
    (hW : Wright I ε δ f) (hB : LocallyBounded I f) (he : 0≤ε) (hd : 0≤δ)
    {a b u : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hu : u ∈ Icc (0:ℝ) 1) :
    f (a+u*(b-a)) ≤ (1-u)*f a+u*f b+4*δ+4*ε*u*(1-u)*(b-a) := by
  have H := segment_bound (chord_wright hW hab (hC.ordConnected.out ha hb))
    (chord_zero f a b) (chord_one f a b)
    (chord_bounded hab.le (hB a ha b hb hab.le)) (mul_nonneg he (sub_nonneg.mpr hab.le)) hd hu
  unfold chord at H
  linarith only [H]
theorem approx_convex {I ε δ f} (hC : Convex ℝ I)
    (hW : Wright I ε δ f) (hB : LocallyBounded I f) (he : 0≤ε) (hd : 0≤δ) :
    ApproxConv I (4*ε) (4*δ) f := by
  intro x hx y hy t ht
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · have H := ordered_pair hC hW hB he hd hx hy hxy
      (show 1-t ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    rw [show x+(1-t)*(y-x)=t*x+(1-t)*y by ring] at H
    rw [abs_of_nonpos (sub_nonpos.mpr hxy.le)]
    linarith only [H]
  · rw [show t*x+(1-t)*x=x by ring,sub_self,abs_zero,mul_zero,add_zero]
    linarith
  · have H := ordered_pair hC hW hB he hd hy hx hyx ht
    rw [show y+t*(x-y)=t*x+(1-t)*y by ring] at H
    rw [abs_of_pos (sub_pos.mpr hyx)]
    linarith only [H]
end Pales
