import TAlgebra
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

def q (y:ℝ) : ℝ := 1/(1+y)
def hp (y:ℝ) : ℝ := (q y-h y)/(2*y)
def hpp (y:ℝ) : ℝ := (3*h y-3*q y-2*y*(q y)^2)/(4*y^2)

def g2 (y:ℝ) : ℝ := (g y)^2
def g2p (y:ℝ) : ℝ := -4*(2-h y)*hp y/(h y)^3

theorem h_deriv {y:ℝ} (hy:0<y) : HasDerivAt h (hp y) y := by
  have hs : 0<√y := Real.sqrt_pos.2 hy
  have H := ((Real.hasDerivAt_arctan (√y)).comp y (Real.hasDerivAt_sqrt hy.ne')).div (Real.hasDerivAt_sqrt hy.ne') hs.ne'
  have he : h =ᶠ[𝓝 y] fun x=>Real.arctan (√x)/√x := by
    filter_upwards [eventually_ne_nhds hy.ne'] with x hx
    simp [h,hx]
  have H' := H.congr_of_eventuallyEq he
  convert H' using 1 <;> try rfl
  unfold hp q h
  rw [if_neg hy.ne']
  simp only [Function.comp_apply]
  have hs2 := Real.sq_sqrt hy.le
  have hy' : y ≠ 0 := hy.ne'
  field_simp [hs.ne',hy']
  rw [hs2]; ring

theorem q_deriv {y:ℝ} (hy:0<y) : HasDerivAt q (-(q y)^2) y := by
  have H := (hasDerivAt_const y (1:ℝ)).div ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)) (by linarith : 1+y≠0)
  convert H using 1 <;> try rfl
  unfold q; simp; ring

theorem hp_deriv {y:ℝ} (hy:0<y) : HasDerivAt hp (hpp y) y := by
  have H := ((q_deriv hy).sub (h_deriv hy)).div ((hasDerivAt_id y).const_mul 2) (by positivity : 2*y≠0)
  convert H using 1 <;> try rfl
  simp only [id_eq,mul_one,Pi.sub_apply]
  unfold hp hpp
  field_simp
  ring

theorem g2_cont : ContinuousOn g2 (Icc 0 1) := by
  unfold g2 g
  exact ((continuousOn_const.div h_cont (fun y hy => (h_pos hy.1).ne')).sub continuousOn_const).pow 2

theorem g2_deriv {y:ℝ} (hy:0<y) : HasDerivAt g2 (g2p y) y := by
  have H := (((hasDerivAt_const y (2:ℝ)).div (h_deriv hy) (h_pos hy.le).ne').sub (hasDerivAt_const y (1:ℝ))).pow 2
  convert H using 1 <;> try rfl
  unfold g2p; simp only [zero_mul,zero_sub,sub_zero,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,Pi.sub_apply,Pi.div_apply]
  field_simp [(h_pos hy.le).ne']
  ring

theorem g2p_deriv {y:ℝ} (hy:0<y) : HasDerivAt g2p (4/(h y)^4*((6-2*h y)*(hp y)^2-(2-h y)*h y*hpp y)) y := by
  have hh := h_deriv hy
  have H := ((((hasDerivAt_const y (2:ℝ)).sub hh).const_mul (-4)).mul (hp_deriv hy)).div (hh.pow 3) (pow_ne_zero _ (h_pos hy.le).ne')
  convert H using 1 <;> try rfl
  simp only [zero_sub,Nat.cast_ofNat,Nat.reduceSubDiff,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply]
  field_simp [(h_pos hy.le).ne']
  ring

theorem g2p_deriv_A {y:ℝ} (hy:0<y) : HasDerivAt g2p (A y (h y)/((h y)^4*y^2*(1+y)^2)) y := by
  convert g2p_deriv hy using 1
  unfold A hp hpp q
  field_simp [(h_pos hy.le).ne',hy.ne',show 1+y≠0 by linarith]
  ring

theorem g2_strictConvex : StrictConvexOn ℝ (Icc 0 1) g2 := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc 0 1) g2_cont
  intro y hy
  rw [interior_Icc] at hy
  have hy0 : 0<y := hy.1
  have H : deriv g2 =ᶠ[𝓝 y] g2p := by
    filter_upwards [lt_mem_nhds hy0] with z hz
    exact (g2_deriv hz).deriv
  have hD := (g2p_deriv_A hy0).congr_of_eventuallyEq H
  change 0<deriv (deriv g2) y
  rw [hD.deriv]
  exact div_pos (A_pos hy0 hy.2.le (h_pos hy0.le).le (h_le_H hy0.le)) (by have := h_pos hy0.le; positivity)

theorem g_pos {y : ℝ} (hy:0≤y) : 0<g y := by
  unfold g
  have hh := h_pos hy
  have hh' := (h_le_H hy).trans (H_le_one hy)
  linarith [(le_div_iff₀ hh).mpr (show (2:ℝ)*h y≤2 by linarith)]

theorem g_at_zero : g 0=1 := by rw [g,h_at_zero]; norm_num

theorem g_at_one : g 1=(8-Real.pi)/Real.pi := by
  rw [g,h_at_one]
  field_simp [Real.pi_ne_zero]
  ring

theorem g_chord {y : ℝ} (hy:0<y) (hy':y<1) {r:ℝ} (hr:2<r) :
    (g y)^r < (1-y)*(g 0)^r+y*(g 1)^r := by
  have hsc := g2_strictConvex.2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) (by norm_num : (0:ℝ)≠1)
    (sub_pos.mpr hy') hy (by ring : 1-y+y=1)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,g2] at hsc
  let p:=r/2
  have hp : 1<p := by dsimp [p]; linarith
  have hg0 : 0≤(g 0)^2 := sq_nonneg _
  have hg1 : 0≤(g 1)^2 := sq_nonneg _
  have hs := Real.rpow_lt_rpow (sq_nonneg (g y)) hsc (by linarith : 0<p)
  have hc := (convexOn_rpow hp.le).2 (show (g 0)^2∈Ici 0 from hg0) (show (g 1)^2∈Ici 0 from hg1) (sub_nonneg.mpr hy'.le) hy.le (by ring : 1-y+y=1)
  simp only [smul_eq_mul] at hc
  have hpow (z:ℝ) (hz:0≤z) : (z^2)^p=z^r := by
    rw [←Real.rpow_natCast_mul hz]
    congr 1; dsimp [p]; ring
  rw [hpow _ (g_pos hy.le).le] at hs
  rw [hpow _ (g_pos (by norm_num)).le,hpow _ (g_pos (by norm_num)).le] at hc
  exact hs.trans_le hc

end
end Seiffert
