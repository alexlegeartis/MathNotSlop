import Two
import Mathlib.Topology.Instances.Nat
import Mathlib.Analysis.SpecificLimits.Basic
open Finset Filter Topology
noncomputable section
namespace RS

def poly2 (q δ : ℝ) : ℝ :=
  let v:=q*(1-q)
  let s:=1-2*q
  δ^2/(4*v^2)-s*δ^3/(4*v^3)+3*s^2*δ^4/(16*v^4)

theorem poly_exp (q : ℝ) (n : ℕ) :
    exp2 q n (poly2 q) =
      let v:=q*(1-q)
      let s:=1-2*q
      mom2 q n 2/(4*v^2)-s*mom2 q n 3/(4*v^3)+3*s^2*mom2 q n 4/(16*v^4) := by
  let v:=q*(1-q)
  let s:=1-2*q
  have E : poly2 q=(fun δ=>(4*v^2)⁻¹*δ^2-(s/(4*v^3))*δ^3+(3*s^2/(16*v^4))*δ^4) := by
    funext δ; unfold poly2; dsimp [v,s]; ring
  rw [E,exp2_add,exp2_sub,exp2_scale,exp2_scale,exp2_scale]
  change (4*v^2)⁻¹*mom2 q n 2-s/(4*v^3)*mom2 q n 3+3*s^2/(16*v^4)*mom2 q n 4=_
  dsimp only
  ring

theorem poly_scaled {q : ℝ} (hq : 0<q) (hq1 : q<1) {n : ℕ} (hn : 0<n) :
    (n:ℝ)*exp2 q n (poly2 q) =
      let v:=q*(1-q)
      let s:=1-2*q
      1/(4*v)+5*s^2/(16*v^2*n)+(3*s^2*(1-6*v)/(16*v^3))/(n:ℝ)^2 := by
  rw [poly_exp,moment2 q hn,moment3 q hn,moment4 q hn]
  dsimp only
  field_simp [hq.ne',show 1-q≠0 by linarith,Nat.cast_ne_zero.mpr hn.ne'] <;> ring

theorem taylor_expect {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,0<n →
      |mse2 q n-exp2 q n (poly2 q)|≤C*exp2 q n (fun t=>|t|^5) := by
  obtain ⟨C,hC,H⟩ := taylor_bound q hq hq1
  refine ⟨C,hC,fun n hn=>?_⟩
  let f := fun δ=>δ^2/(2*(q*(1-q))+(1-2*q)*δ)^2-poly2 q δ
  have H' := exp2_mono hq hq1 (f:=fun t=>|f t|) (h:=fun t=>C*|t|^5) (fun t ht ht'=>H t ht ht') hn
  have HH := (exp2_abs hq hq1 n f).trans H'
  unfold f at HH
  rw [exp2_sub,←mse2_exp hq hq1 hn,exp2_scale] at HH
  exact HH

theorem two_expansion {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    let v := q*(1-q)
    let s := 1-2*q
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,0<n →
      |(n:ℝ)*mse2 q n-(1/(4*v)+5*s^2/(16*v^2*n))|≤C/((n:ℝ)*Real.sqrt n) := by
  let v := q*(1-q)
  let s := 1-2*q
  let k := 3*s^2*(1-6*v)/(16*v^3)
  obtain ⟨C,hC,H⟩ := taylor_expect hq hq1
  refine ⟨163*C+|k|,by positivity,?_⟩
  intro n hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn'
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  let A := (n:ℝ)*mse2 q n
  let P := (n:ℝ)*exp2 q n (poly2 q)
  let U := 1/(4*v)+5*s^2/(16*v^2*n)
  have hAP : |A-P|≤163*C/((n:ℝ)*Real.sqrt n) := by
    have H' := mul_le_mul_of_nonneg_left ((H n hn).trans
      (mul_le_mul_of_nonneg_left (abs_five_bound hq hq1 hn) hC)) hn'.le
    have HA : |A-P|=(n:ℝ)*|mse2 q n-exp2 q n (poly2 q)| := by
      dsimp [A,P]
      rw [←mul_sub,abs_mul,abs_of_pos hn']
    rw [HA]
    exact H'.trans_eq (by field_simp [hn'.ne',hs.ne'] <;> ring)
  have hPU : P=U+k/(n:ℝ)^2 := poly_scaled hq hq1 hn
  have hns : Real.sqrt (n:ℝ)≤n := by
    nlinarith [Real.sq_sqrt hn'.le,Real.sqrt_nonneg (n:ℝ)]
  have hPU' : |P-U|≤|k|/((n:ℝ)*Real.sqrt n) := by
    rw [hPU,add_sub_cancel_left,abs_div,abs_of_nonneg (show 0≤(n:ℝ)^2 by positivity)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hns hn'.le])
  change |A-U|≤_
  calc
    _ = |(A-P)+(P-U)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hAP hPU'
    _ = _ := by ring

/-- Fixed unequal proposal, with strict overshoot at every sufficiently large sample size. -/
theorem two_eventual {q : ℝ} (hq : 0<q) (hq1 : q<1) (hne : q≠1/2) :
    ∀ᶠ n : ℕ in atTop,var2 q<(n:ℝ)*mse2 q n := by
  let v := q*(1-q)
  let s := 1-2*q
  let K := 5*s^2/(16*v^2)
  have hv : 0<v := by positivity
  have hs : s≠0 := by intro h; apply hne; dsimp [s] at h; linarith
  have hK : 0<K := by positivity
  obtain ⟨C,hC,H⟩ := two_expansion hq hq1
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((C/K+1)^2))] with n hn hN
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have he : |(n:ℝ)*mse2 q n-(1/(4*v)+K/n)|≤C/((n:ℝ)*Real.sqrt n) := by
    rw [show K/n=5*s^2/(16*v^2*n) by unfold K; rw [div_div]]
    exact H n hn
  have hroot : C/K+1≤Real.sqrt (n:ℝ) := by
    rw [←Real.sqrt_sq (show 0≤C/K+1 by positivity)]
    exact Real.sqrt_le_sqrt hN
  have hCK : C<K*Real.sqrt (n:ℝ) := by
    have Hh := mul_le_mul_of_nonneg_left hroot hK.le
    have HH : K*(C/K+1)=C+K := by field_simp [hK.ne'] <;> ring
    rw [HH] at Hh; linarith
  have hsmall : C/((n:ℝ)*Real.sqrt n)<K/n := by
    apply (div_lt_iff₀ (by positivity : 0<(n:ℝ)*Real.sqrt n)).2
    simpa [div_eq_mul_inv,hn'.ne',mul_assoc,mul_comm,mul_left_comm] using hCK
  rw [var2_eq hq hq1]
  change 1/(4*v)<_
  linarith [(abs_le.mp he).1]

end RS
