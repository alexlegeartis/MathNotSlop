import Constants
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FromHH
open Set Filter

noncomputable def T (x B : ℝ) : ℝ :=
  1-(x-(1-Real.exp (-B*x)))/(Real.exp ((1-B)*x)-1)

theorem exp_neg_quad {z : ℝ} (hz : 0≤z) : Real.exp (-z)≤1-z+z^2/2 := by
  let F : ℝ→ℝ := fun t ↦ 1-t+t^2/2-Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt F (-1+t+Real.exp (-t)) t := by
    have H := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).pow 2).div_const 2)).sub ((hasDerivAt_id t).neg.exp)
    change HasDerivAt F (0-1+((2:ℝ)*t^(2-1)*1)/2-Real.exp (-t)*(-1)) t at H
    have he : 0-1+((2:ℝ)*t^(2-1)*1)/2-Real.exp (-t)*(-1)=(-1+t+Real.exp (-t)) := by ring
    rwa [he] at H
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
    intro x hx
    linarith [Real.add_one_le_exp (-x)]
  have H := hm (show (0:ℝ)∈Ici 0 from Set.mem_Ici.mpr le_rfl) hz hz
  simpa [F] using (show 0≤F z by simpa [F] using H)

theorem T_lower {x B : ℝ} (hx : 0<x) (hB : 0≤B) (hB' : B≤1/4) :
    (1-2*B)*x/(2*(1-B)+(1-B)^2*x) ≤ T x B := by
  let Q : ℝ := 1-B
  have hQ : 0<Q := by dsimp [Q]; linarith
  have hs : 0<Q*x := mul_pos hQ hx
  have hn : 0≤x-(1-Real.exp (-B*x)) := by
    have he := Real.add_one_le_exp (-B*x)
    have hp : 0≤(1-B)*x := mul_nonneg (by linarith) hx.le
    linarith
  have hA : x-(1-Real.exp (-B*x))≤Q*x+B^2*x^2/2 := by
    have he := exp_neg_quad (mul_nonneg hB hx.le)
    rw [←neg_mul] at he
    dsimp [Q]; nlinarith
  have hD : Q*x+Q^2*x^2/2≤Real.exp (Q*x)-1 := by
    nlinarith [Real.quadratic_le_exp_of_nonneg hs.le]
  have hD0 : 0<Q*x+Q^2*x^2/2 := by positivity
  have htop : (x-(1-Real.exp (-B*x)))/(Real.exp (Q*x)-1) ≤
      (Q*x+B^2*x^2/2)/(Q*x+Q^2*x^2/2) := by
    calc
      _ ≤ (x-(1-Real.exp (-B*x)))/(Q*x+Q^2*x^2/2) :=
        div_le_div_of_nonneg_left hn hD0 hD
      _ ≤ _ := div_le_div_of_nonneg_right hA hD0.le
  have eq : 1-(Q*x+B^2*x^2/2)/(Q*x+Q^2*x^2/2)=
      (1-2*B)*x/(2*Q+Q^2*x) := by
    field_simp [ne_of_gt hD0,show 2*Q+Q^2*x≠0 from ne_of_gt (by positivity)]
    dsimp [Q]; ring
  unfold T
  change (1-2*B)*x/(2*Q+Q^2*x) ≤ 1-(x-(1-Real.exp (-B*x)))/(Real.exp (Q*x)-1)
  rw [←eq]; linarith

theorem sqrt40_pos : 0<Real.sqrt 40 := Real.sqrt_pos.2 (by norm_num)
theorem sqrt40_lt_seven : Real.sqrt 40<7 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤40 by norm_num)
  nlinarith [Real.sqrt_nonneg (40:ℝ)]

theorem later_poly {k : ℕ} (hk : 2≤k) :
    2*q k*Real.sqrt 40≤4*((k:ℝ)*(2*(k:ℝ)+3)-10*(q k)^2)*a k := by
  rcases eq_or_lt_of_le hk with rfl|hk'
  · have hs : Real.sqrt 40<127/20 := by
      have h := Real.sq_sqrt (show (0:ℝ)≤40 by norm_num)
      nlinarith [Real.sqrt_nonneg (40:ℝ)]
    norm_num [q,a] at *
    linarith
  · have hK : 3≤(k:ℝ) := by exact_mod_cast (show 3≤k by omega)
    have hq := q_le k
    have hq0 := (q_pos k).le
    have hq2 : (q k)^2≤1 := by nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
    have hA := a_lower k
    have hc : 4*((k:ℝ)+1)≤(k:ℝ)*(2*(k:ℝ)+3)-10*(q k)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show (0:ℝ)≤k by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hc (a_pos k).le
    have h2 : (1:ℝ)≤((k:ℝ)+1)*a k := by
      have H := (div_le_iff₀ (show 0<(k:ℝ)+1 by positivity)).1 hA
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right hq (sqrt40_pos.le)
    linarith [sqrt40_lt_seven]

theorem later_steps {k : ℕ} (hk : 2≤k) {lam : ℝ} (hL : 0<lam)
    (hLs : lam≤Real.sqrt 40) :
    lam^2/(4*((k:ℝ)+1)*(2*(k:ℝ)+3)) ≤ T (lam*a k) (beta k) := by
  have ha := a_pos k
  have hq := q_pos k
  have hb : 0≤beta k := (beta_pos k).le
  have hb' := beta_le_quarter (show 1≤k by omega)
  apply le_trans _ (T_lower (mul_pos hL ha) hb hb')
  have hQ : 1-beta k=q k := by unfold beta; ring
  rw [hQ]
  have hP : 0<4*((k:ℝ)+1)*(2*(k:ℝ)+3) := by positivity
  have hD : 0<2*q k+(q k)^2*(lam*a k) := by positivity
  apply (div_le_div_iff₀ hP hD).2
  have hp := mul_nonneg (sub_nonneg.mpr hLs) (add_nonneg hL.le sqrt40_pos.le)
  have he40 := Real.sq_sqrt (show (0:ℝ)≤40 by norm_num)
  have hlam2 : lam^2≤40 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hLs (show 0≤2*q k by positivity)
  have h2 := mul_le_mul_of_nonneg_left hlam2 (show 0≤(q k)^2*a k by positivity)
  have h3 := later_poly hk
  have he : 4*((k:ℝ)+1)*(2*(k:ℝ)+3)*(1-2*beta k)=4*(k:ℝ)*(2*(k:ℝ)+3) := by
    rw [beta_eq]; field_simp; ring
  have hsmall : lam*(2*q k+(q k)^2*(lam*a k)) ≤
      4*((k:ℝ)+1)*(2*(k:ℝ)+3)*(1-2*beta k)*a k := by
    rw [he]; nlinarith
  have H := mul_le_mul_of_nonneg_left hsmall hL.le
  nlinarith

end FromHH
