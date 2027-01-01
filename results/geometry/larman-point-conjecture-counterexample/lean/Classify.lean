import EvenBridge
import Axis
import Mathlib.Tactic.LinearCombination
namespace Larman
noncomputable section

lemma normal_coords {n : V} {k : ℝ} (h : Mirror K ustar (1/4) n k) :
    n.2.2.1 = -n.1 ∧ 2*n.1^2+n.2.1^2+n.2.2.2^2=1 := by
  have he := h.2.1
  simp [dot,ustar] at he
  have h1 : n.2.2.1 = -n.1 := by linarith
  refine ⟨h1,?_⟩
  have H := h.1
  unfold dot at H
  rw [h1] at H
  nlinarith
lemma classify_axes {n : V} {k : ℝ} (h : Mirror K ustar (1/4) n k) :
    (n.1=0 ∧ n.2.1=0) ∨ (n.1=0 ∧ n.2.2.2=0) ∨ (n.2.1=0 ∧ n.2.2.2=0) := by
  have he := mirror_even h
  have h8 := even8 _ _ _ _ _ _ _ _ _ _ he
  apply axis_only (normal_coords h).2
  · exact h8
  · intro hc
    have H (t : ℝ) (ht : |t|<1/2) :
        evenP (Acoef n) (Bcoef n k) 0 (Dcoef n) (Ecoef n k) 0 0 0 1 (1/4) t=0 := by
      simpa [Ccoef,Fcoef,Gcoef,Hcoef,Icoef,hc] using he t ht
    exact even4 _ _ _ _ _ _ H

lemma no_s_axis {n : V} {k : ℝ} (h : Mirror K ustar (1/4) n k)
    (hb : n.2.1=0) (hc : n.2.2.2=0) : False := by
  have h1 := (normal_coords h).2
  rw [hb,hc] at h1
  have hu : 2*n.1^2=1 := by nlinarith
  let r : ℝ := 2*n.1*(n.1/4+k)
  have he (t : ℝ) (ht : |t|<1/2) :
      (r-t)^2+(1/4-(r-t))^2+(r-t)^4 - (t^2+(1/4-t)^2+t^4)=0 := by
    let z := Real.sqrt (WW t 0)
    have hz : z^2=WW t 0 := Real.sq_sqrt (ww_pos_s ht).le
    have hne : z ≠ 0 := (Real.sqrt_pos.2 (ww_pos_s ht)).ne'
    have HH := boundary_image h hz hne
    rw [reflected_sec h.2.1,hb,hc] at HH
    have hs : t-2*(2*n.1*t+0*0+0*z-n.1/4-k)*n.1 = r-t := by
      unfold r
      linear_combination (-2*t)*hu
    rw [hs] at HH
    simp only [mul_zero,sub_zero] at HH
    rw [sec_F, hz,WW,WW] at HH
    linear_combination HH
  have hr : r=0 := by
    have H : -4*r=0 := by
      linear_combination (1000/6:ℝ)*(he (3/10) (by norm_num)-3*he (2/10) (by norm_num)+3*he (1/10) (by norm_num)-he 0 (by norm_num))
    linarith
  have H := he (1/10) (by norm_num)
  rw [hr] at H
  norm_num at H

lemma y_axis_kzero {n : V} {k : ℝ} (h : Mirror K ustar (1/4) n k)
    (ha : n.1=0) (hc : n.2.2.2=0) : k=0 := by
  have H := (normal_coords h).2
  rw [ha,hc] at H
  have hb : n.2.1^2=1 := by nlinarith
  have hb0 : n.2.1 ≠ 0 := by intro hh; rw [hh] at hb; norm_num at hb
  let z := Real.sqrt (WW 0 0)
  have ht : |(0:ℝ)| < 1/2 := by norm_num
  have hz : z^2=WW 0 0 := Real.sq_sqrt (ww_pos_y ht).le
  have hp : z ≠ 0 := (Real.sqrt_pos.2 (ww_pos_y ht)).ne'
  have H1 := boundary_image h hz hp
  rw [reflected_sec h.2.1,ha,hc] at H1
  have hr : 0-2*(2*0*0+n.2.1*0+0*z-0/4-k)*n.2.1=2*k*n.2.1 := by ring
  rw [hr] at H1
  simp only [mul_zero,sub_zero] at H1
  rw [sec_F,hz,WW,WW] at H1
  have hk : (2*k*n.2.1)^2=0 := by
    nlinarith [sq_nonneg ((2*k*n.2.1)^2)]
  have he : 2*k*n.2.1=0 := by nlinarith only [hk]
  rcases mul_eq_zero.mp he with hk|hh
  · linarith
  · exact False.elim (hb0 hh)

lemma z_axis_kzero {n : V} {k : ℝ} (h : Mirror K ustar (1/4) n k)
    (ha : n.1=0) (hb : n.2.1=0) : k=0 := by
  have H := (normal_coords h).2
  rw [ha,hb] at H
  have hc : n.2.2.2^2=1 := by nlinarith
  have hc0 : n.2.2.2 ≠ 0 := by intro hh; rw [hh] at hc; norm_num at hc
  let z := Real.sqrt (WW 0 0)
  have ht : |(0:ℝ)| < 1/2 := by norm_num
  have hz : z^2=WW 0 0 := Real.sq_sqrt (ww_pos_y ht).le
  have hp : z ≠ 0 := (Real.sqrt_pos.2 (ww_pos_y ht)).ne'
  have hzneg : (-z)^2=WW 0 0 := by rw [neg_sq,hz]
  have H1 := boundary_image h hz hp
  have H2 := boundary_image h hzneg (neg_ne_zero.mpr hp)
  rw [reflected_sec h.2.1,ha,hb] at H1 H2
  simp only [mul_zero,sub_zero,zero_mul,zero_add,zero_div] at H1 H2
  have R (w : ℝ) : w-2*(n.2.2.2*w-k)*n.2.2.2 = -w+2*k*n.2.2.2 := by
    linear_combination (-2*w)*hc
  rw [R] at H1 H2
  rw [sec_F,← hz] at H1 H2
  have t : z*(2*k*n.2.2.2)=0 := by linear_combination (H2-H1)/4
  rcases mul_eq_zero.mp t with h0|h0
  · exact False.elim (hp h0)
  · rcases mul_eq_zero.mp h0 with h0|h0
    · linarith
    · exact False.elim (hc0 h0)

theorem section_mirrors {n : V} {k : ℝ} (h : Mirror K ustar (1/4) n k) :
    k=0 ∧ n.1=0 ∧ n.2.2.1=0 ∧
        ((n.2.1=0 ∧ n.2.2.2^2=1) ∨ (n.2.2.2=0 ∧ n.2.1^2=1)) := by
  obtain ⟨h3,hn⟩ := normal_coords h
  rcases classify_axes h with ⟨ha,hb⟩|⟨ha,hc⟩|⟨hb,hc⟩
  · have hk := z_axis_kzero h ha hb
    refine ⟨hk,ha,by rw [h3,ha,neg_zero],Or.inl ⟨hb,?_⟩⟩
    rw [ha,hb] at hn
    nlinarith
  · have hk := y_axis_kzero h ha hc
    refine ⟨hk,ha,by rw [h3,ha,neg_zero],Or.inr ⟨hc,?_⟩⟩
    rw [ha,hc] at hn
    nlinarith
  · exact False.elim (no_s_axis h hb hc)

theorem p_not_revolution : ¬ RevolutionPoint K p := by
  rintro ⟨_,H⟩
  have hu : ustar ≠ 0 := by intro he; have hh := congrArg Prod.fst he; norm_num [ustar] at hh
  have hp : dot p ustar=1/4 := by norm_num [p,ustar,dot]
  obtain ⟨n,h⟩ := H ustar hu
  rw [hp] at h
  obtain ⟨hk,h1,h3,hh⟩ := section_mirrors h
  unfold p dot at hk
  simp only [h1,h3,mul_zero,zero_add,add_zero] at hk
  rcases hh with ⟨h2,h4⟩|⟨h4,h2⟩
  · rw [h2] at hk
    norm_num at hk
    rw [hk] at h4
    norm_num at h4
  · rw [h4] at hk
    norm_num at hk
    rw [hk] at h2
    norm_num at h2
end
end Larman
