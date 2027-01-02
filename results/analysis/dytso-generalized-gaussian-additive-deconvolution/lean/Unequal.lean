import Spacing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Filter Topology Set
namespace Spacing
lemma slopes {x : ℕ→ℝ} (hx : Tendsto x atTop atTop)
    (hi : ∀ᶠ n in atTop, x n < x (n+1)) (p : ℝ) :
    ∃ y : ℕ → ℝ, Tendsto y atTop atTop ∧ (∀ᶠ n in atTop, y n < y (n+1)) ∧
      ∀ᶠ n in atTop, x n < y n ∧ y n < x (n+1) ∧
        x (n+1)^p-x n^p=p*y n^(p-1)*(x (n+1)-x n) := by
  classical
  have aux (n : ℕ) (h : 0 < x n ∧ x n < x (n+1)) :
      ∃ u ∈ Ioo (x n) (x (n+1)), x (n+1)^p-x n^p=p*u^(p-1)*(x (n+1)-x n) := by
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun v : ℝ => v^p)
      (fun v : ℝ => p*v^(p-1)) h.2
      (fun v hv => (Real.hasDerivAt_rpow_const (p := p)
        (Or.inl (h.1.trans_le hv.1).ne')).continuousAt.continuousWithinAt)
      (fun v hv => Real.hasDerivAt_rpow_const (Or.inl (h.1.trans hv.1).ne'))
    exact ⟨u,hu,((eq_div_iff (sub_pos.mpr h.2).ne').mp he).symm⟩
  choose! y hy he using aux
  have ev := (hx.eventually (eventually_gt_atTop 0)).and hi
  refine ⟨y,tendsto_atTop_mono' _ (ev.mono fun n hn => (hy n hn).1.le) hx,?_,?_⟩
  · filter_upwards [ev,(tendsto_add_atTop_nat 1).eventually ev] with n h h'
    exact (hy n h).2.trans (hy (n+1) h').1
  · exact ev.mono fun n h => ⟨(hy n h).1,(hy n h).2,he n h⟩
lemma increment {z : ℕ→ℝ} {L c D b : ℝ} (hL : 0<L) (hb : 1<b) (hb' : b<2)
    (hz : Phase z id L c D) :
    ∃ v : ℕ→ℝ, Tendsto v atTop atTop ∧
      Tendsto (fun n => v (n+1)-v n) atTop (𝓝 0) ∧
      Tendsto (fun n => z (n+1)^b-z n^b-v n) atTop (𝓝 0) := by
  let x := fun n : ℕ => (n:ℝ)+c
  let e := fun n => z n-L*x n
  have hx : Tendsto x atTop atTop := grow tendsto_id c
  have he : Tendsto e atTop (𝓝 0) := small tendsto_id hz
  have hed : Tendsto (fun n => e n*x n) atTop (𝓝 D) := hz
  have ht : Tendsto z atTop atTop := ((hx.const_mul_atTop hL).atTop_add he).congr'
    (Eventually.of_forall fun n => by dsimp [e]; ring)
  have h1 := tendsto_add_atTop_nat 1
  have hd : Tendsto (fun n => z (n+1)-z n) atTop (𝓝 L) := by
    have a := ((he.comp h1).sub he).add_const L
    simp only [sub_zero,zero_add] at a
    refine a.congr' (Eventually.of_forall fun n => ?_)
    simp [x,e]; ring
  have hd' : Tendsto (fun n => (z (n+1)-z n-L)*x n) atTop (𝓝 0) := by
    have a := ((hed.comp h1).sub hed).sub (he.comp h1)
    simp only [sub_self,sub_zero] at a
    refine a.congr' (Eventually.of_forall fun n => ?_)
    simp [e,x]; ring
  obtain ⟨y,hy,hi,H⟩ := slopes ht
    ((hd.eventually (lt_mem_nhds hL)).mono fun n h => sub_pos.mp h) b
  have yr : Tendsto (fun n => y n/x n) atTop (𝓝 L) := by
    have a := (he.div_atTop hx).add_const L
    have a' := ((hd.add he).div_atTop hx).add_const L
    simp only [zero_add] at a a'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a a'
    · filter_upwards [H,hx.eventually (eventually_gt_atTop 0)] with n hn hp
      change 0 < x n at hp
      dsimp [e]
      field_simp
      linarith [hn.1]
    · filter_upwards [H,hx.eventually (eventually_gt_atTop 0)] with n hn hp
      change 0 < x n at hp
      dsimp [e]
      field_simp
      linarith [hn.2.1]
  have decay (w : ℕ→ℝ) (hw : Tendsto w atTop atTop) :
      Tendsto (fun n => w n ^ ((b-1)-1)) atTop (𝓝 0) := by
    rw [show b-1-1 = -(2-b) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith : 0<2-b)).comp hw
  let v := fun n => (b*L)*y n^(b-1)
  refine ⟨v,((tendsto_rpow_atTop (by linarith : 0<b-1)).comp hy).const_mul_atTop
    (mul_pos (by linarith) hL),?_,?_⟩
  · obtain ⟨w,hw,_,W⟩ := slopes hy hi (b-1)
    have upper := (((decay w hw).const_mul (b-1)).mul
      ((hd.comp h1).add hd)).const_mul (b*L)
    simp only [mul_zero,zero_mul] at upper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) upper
    · filter_upwards [H,W,ht.eventually (eventually_gt_atTop 0)] with n h g hp
      have hwp : 0<w n := lt_trans hp (h.1.trans g.1)
      unfold v
      rw [← mul_sub,g.2.2]
      exact mul_nonneg (mul_nonneg (by linarith) hL.le)
        (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hwp.le _))
        (sub_nonneg.mpr (g.1.trans g.2.1).le))
    · filter_upwards [H,h1.eventually H,W,ht.eventually (eventually_gt_atTop 0)] with n h h' g hp
      have hwp : 0<w n := lt_trans hp (h.1.trans g.1)
      dsimp [v]
      rw [← mul_sub,g.2.2]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) hL.le)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (Real.rpow_nonneg hwp.le _))
      have hh : y (n+1)<z (n+1+1) := h'.2.1
      linarith [h.1]
  · have a := ((hd'.mul yr).mul (decay y hy)).const_mul b
    simp only [zero_mul,mul_zero] at a
    refine a.congr' ?_
    filter_upwards [H,hx.eventually (eventually_gt_atTop 0),hy.eventually (eventually_gt_atTop 0)]
      with n h hp hq
    dsimp [v]
    rw [h.2.2,Real.rpow_sub_one (ne_of_gt hq) (b-1)]
    field_simp
    <;> ring
end Spacing
