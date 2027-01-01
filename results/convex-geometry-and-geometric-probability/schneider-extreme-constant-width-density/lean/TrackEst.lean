import Track
import Expansion
import Uniform
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def outward (u x : ℝ→E) (s t : ℝ) : E := x t+(s*gap u x t)•u t
noncomputable def offsetD (u x y : ℝ→E) (s t h : ℝ) : ℝ :=
  ‖outward u x s t-(y (t+h)-(s*gap u x (t+h))•u (t+h))‖^2
noncomputable def offsetB (u x : ℝ→E) (t h : ℝ) : E :=
  gap u x t•u t+gap u x (t+h)•u (t+h)
theorem offset_eq (u x y : ℝ→E) (s t h : ℝ) :
    offsetD u x y s t h =
      baseCross x y t h+2*s*⟪x t-y (t+h),offsetB u x t h⟫_ℝ+s^2*‖offsetB u x t h‖^2 := by
  unfold offsetD outward offsetB baseCross
  rw [show x t+(s*gap u x t)•u t-(y (t+h)-(s*gap u x (t+h))•u (t+h))=
    (x t-y (t+h))+s•(gap u x t•u t+gap u x (t+h)•u (t+h)) by
      simp only [smul_add,smul_smul]; abel,
      norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring
theorem uniform_second {x y u : ℝ→E} (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hu : ContDiff ℝ 2 u) (L : ℝ) {ε : ℝ} (he : 0<ε)
    (origin : ∀ t, baseCross x y t 0=1 ∧ crossD1 x y t 0=0 ∧
      crossD2 x y t 0= -2*gap u x t) :
    ∃ δ>0, ∀ t∈Icc 0 L, ∀ h, 0<h → h≤δ →
      |baseCross x y t h-(1-gap u x t*h^2)|≤ε*h^2 := by
  let K := Icc (0:ℝ) L ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hc : Continuous (fun z : ℝ×ℝ×ℝ => crossD2 x y z.1 z.2.1) := by
    have H := hy.continuous_deriv (by decide)
    have J := (hy.deriv' (n:=1)).continuous_deriv_one
    unfold crossD2
    exact (continuous_const.mul ((H.comp (continuous_fst.add continuous_snd.fst)).norm.pow 2)).sub
      (continuous_const.mul ((hx.continuous.comp continuous_fst).sub
      (hy.continuous.comp (continuous_fst.add continuous_snd.fst)) |>.inner
      (J.comp (continuous_fst.add continuous_snd.fst))))
  obtain ⟨d,hd,H⟩ := uniformOrigin (K:=K) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hc.continuousOn (show 0<2*ε by linarith)
  refine ⟨min d 1,lt_min hd (by norm_num),?_⟩
  intro t ht h hh hδ
  have hp := origin t
  obtain ⟨z,hz,hbase⟩ := secondPoint (baseCross x y t) (crossD1 x y t) (crossD2 x y t)
    hh hp.2.1 (fun s _ => (cross_derivatives hy t s).1) (fun s _ => (cross_derivatives hy t s).2)
  have hz1 : z≤1 := hz.2.le.trans (hδ.trans (min_le_right _ _))
  have hzd : |z|≤d := by rw [abs_of_pos hz.1]; exact hz.2.le.trans (hδ.trans (min_le_left _ _))
  have Hj := H t z 0 ⟨ht,⟨⟨hz.1.le,hz1⟩,by simp⟩⟩ ⟨ht,by simp⟩ hzd (by simpa using hd.le)
  change |crossD2 x y t z-crossD2 x y t 0|≤2*ε at Hj
  rw [hp.2.2] at Hj
  rw [hp.1] at hbase
  have hmul := mul_le_mul_of_nonneg_right (abs_le.mp Hj).2 (sq_nonneg h)
  have hmul' := mul_le_mul_of_nonneg_right (abs_le.mp Hj).1 (sq_nonneg h)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem uniform_offset {x y u : ℝ→E} (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hu : ContDiff ℝ 2 u) (L : ℝ) (hL : 0<L) {ε : ℝ} (he : 0<ε)
    (unit : ∀ t, ‖u t‖=1) (pair : ∀ t,x t-y t=u t)
    (origin : ∀ t, baseCross x y t 0=1 ∧ crossD1 x y t 0=0 ∧
      crossD2 x y t 0= -2*gap u x t) :
    ∃ δ>0, ∀ t∈Icc 0 L, ∀ h s, 0<h → h≤δ → 0<s → s≤δ →
      |offsetD u x y s t h-(1+gap u x t*(4*s-h^2))|≤ε*(h^2+s) := by
  obtain ⟨d,hd,E⟩ := uniform_second hx hy hu L he origin
  let K := Icc (0:ℝ) L ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hgc := gap_continuous hu hx
  have hb : Continuous (fun z : ℝ×ℝ×ℝ => offsetB u x z.1 z.2.1) := by
    unfold offsetB
    exact ((hgc.comp continuous_fst).smul (hu.continuous.comp continuous_fst)).add
      ((hgc.comp (continuous_fst.add continuous_snd.fst)).smul
       (hu.continuous.comp (continuous_fst.add continuous_snd.fst)))
  have hc : Continuous (fun z : ℝ×ℝ×ℝ =>
      2*⟪x z.1-y (z.1+z.2.1),offsetB u x z.1 z.2.1⟫_ℝ+z.2.2*‖offsetB u x z.1 z.2.1‖^2) := by
    exact (continuous_const.mul (((hx.continuous.comp continuous_fst).sub
      (hy.continuous.comp (continuous_fst.add continuous_snd.fst))).inner hb)).add
      (continuous_snd.snd.mul (hb.norm.pow 2))
  obtain ⟨e,he',F⟩ := uniformOrigin (K:=K) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hc.continuousOn he
  let δ := min d (min e 1)
  have hδ : 0<δ := lt_min hd (lt_min he' (by norm_num))
  refine ⟨δ,hδ,?_⟩
  intro t ht h s hh hle hs sle
  have h1 : h≤1 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have s1 : s≤1 := sle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he1 : |h|≤e := by rw [abs_of_pos hh]; exact hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he2 : |s|≤e := by rw [abs_of_pos hs]; exact sle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have H := F t h s ⟨ht,⟨⟨hh.le,h1⟩,⟨hs.le,s1⟩⟩⟩ ⟨ht,by simp⟩ he1 he2
  have B0 : offsetB u x t 0=(2*gap u x t)•u t := by unfold offsetB; rw [add_zero,←add_smul]; congr 1; ring
  change |(2*⟪x t-y (t+h),offsetB u x t h⟫_ℝ+s*‖offsetB u x t h‖^2)-
    (2*⟪x t-y (t+0),offsetB u x t 0⟫_ℝ+0*‖offsetB u x t 0‖^2)| ≤ ε at H
  rw [add_zero,pair,B0,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,zero_mul,add_zero] at H
  have J := E t ht h hh (hle.trans (min_le_left _ _))
  rw [offset_eq]
  have H1 := mul_le_mul_of_nonneg_right (abs_le.mp H).1 hs.le
  have H2 := mul_le_mul_of_nonneg_right (abs_le.mp H).2 hs.le
  exact abs_le.mpr ⟨by linarith [(abs_le.mp J).1], by linarith [(abs_le.mp J).2]⟩
end CW
