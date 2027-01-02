import Range
namespace QHyp
open Set Filter
open scoped Topology
def jball (x : V n) (r : ℝ) : Set (V n) := {y | 0<deltaB y ∧ jB x y<r}
def kball (x : V n) (r : ℝ) : Set (V n) := {y | 0<deltaB y ∧ k deltaB x y<r}
noncomputable def innerRadius (r : ℝ) := Real.log (1+2*Real.sinh (r/2))
theorem inclusions {n : ℕ} (U : BallUpper n) {x : V n} (hx : 0<deltaB x) {r : ℝ} (hr : 0<r) :
    jball x (innerRadius r) ⊆ kball x r ∧ kball x r ⊆ jball x r := by
  constructor
  · rintro y ⟨hy,hj⟩
    refine ⟨hy,?_⟩
    by_cases h : x=y
    · subst y; rw [k_self hx]; exact hr
    have hs : 0<Real.sinh (r/2) := Real.sinh_pos_iff.mpr (by linarith)
    have ht := t_nonneg x y hx hy
    rw [j_eq x y hx hy,innerRadius] at hj
    have hlt : 1+2*tRatio x y<1+2*Real.sinh (r/2) :=
      (Real.strictMonoOn_log.lt_iff_lt (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))).mp hj
    have H := Real.arsinh_lt_arsinh.mpr (show tRatio x y<Real.sinh (r/2) by linarith)
    rw [Real.arsinh_sinh] at H
    exact (upper U hx hy h).trans (by linarith)
  · rintro y ⟨hy,hk⟩
    exact ⟨hy,(ball_lower hx hy).trans_lt hk⟩
theorem inner_sharp {n : ℕ} (H : HalfFormula n) {r s : ℝ}
    (hr : 0<r) (hs : innerRadius r<s) :
    ∃ x : V n, 0<deltaB x ∧ ¬jball x s ⊆ kball x r := by
  let t0 := Real.sinh (r/2)
  have ht0 : 0<t0 := Real.sinh_pos_iff.mpr (by linarith)
  have hC : ContinuousAt (fun t : ℝ => Real.log (1+2*t)) t0 := by
    apply ContinuousAt.log _ (by positivity)
    fun_prop
  have hE : ∀ᶠ t in 𝓝[>] t0, Real.log (1+2*t)<s :=
    hC.continuousWithinAt (gt_mem_nhds hs)
  obtain ⟨t,ht,htj⟩ := ((show ∀ᶠ t in 𝓝[>] t0, t∈Ioi t0 from self_mem_nhdsWithin).and hE).exists
  have ht' : 0<t := ht0.trans ht
  have hk : r<2*Real.arsinh t := by
    have H := Real.arsinh_lt_arsinh.mpr (show t0<t from ht)
    dsimp [t0] at H
    rw [Real.arsinh_sinh] at H
    linarith
  obtain ⟨hd,hD,_,_,_⟩ := start_values ht'
  obtain ⟨d,hd',hdK⟩ := sharp_approx H ht' hd hD hk
  obtain ⟨hx,hy,htD⟩ := sharp_data n ht' hd'.1 (hd'.2.trans hD)
  refine ⟨_,hx,?_⟩
  intro hi
  have hj : Y n t d∈jball (X n t d) s := ⟨hy,by rw [j_eq _ _ hx hy,htD]; exact htj⟩
  exact (not_lt_of_ge hdK.le) (hi hj).2
theorem outer_sharp (n : ℕ) {r s : ℝ} (hr : 0<r) (hs : s<r) :
    ∃ x : V n, 0<deltaB x ∧ ¬kball x r ⊆ jball x s := by
  let z := (max s 0+r)/2
  have hz : 0<z := by dsimp [z]; linarith [le_max_right s 0]
  have hzs : s<z := by dsimp [z]; linarith [le_max_left s 0, max_lt hs hr]
  have hzr : z<r := by dsimp [z]; linarith [max_lt hs hr]
  let R := 1-Real.exp (-z)
  have hR : 0<R := by dsimp [R]; exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hR' : R<1 := by dsimp [R]; linarith [Real.exp_pos (-z)]
  let y := v2 n R 0
  have hN : ‖y‖=R := by simp [y,v2_norm,Real.sqrt_sq hR.le]
  have hy : 0<deltaB y := by unfold deltaB; rw [hN]; linarith
  have hx : 0<deltaB (0:V n) := by simp [deltaB]
  have hj : jB 0 y=z := by
    unfold jB deltaB
    simp only [norm_zero,sub_zero,zero_sub,norm_neg]
    rw [hN,min_eq_right (by linarith)]
    have HE : 1-R=Real.exp (-z) := by simp [R]
    rw [show 1+R/(1-R)=1/(1-R) by field_simp [show 1-R≠0 by linarith] <;> ring,HE]
    simp [Real.log_div,Real.exp_ne_zero]
  refine ⟨0,hx,?_⟩
  intro h
  have hmem : y∈kball (0:V n) r := ⟨hy,by rw [radial hy,hj]; exact hzr⟩
  have hh := (h hmem).2
  rw [hj] at hh
  linarith
end QHyp
