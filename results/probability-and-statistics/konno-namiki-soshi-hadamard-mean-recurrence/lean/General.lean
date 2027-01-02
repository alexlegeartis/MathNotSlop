import Series
import Gauge
import Endpoints
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Filter Finset Matrix MeasureTheory Set Real Function
open scoped Classical ComplexConjugate BigOperators Matrix Interval
namespace KNS

theorem anti_B_GF (C : Coin) (h : ‖C.C 0 0‖=0) (z : ℝ) (hz : 0≤z) (hz1 : z<1) :
    HasSum (fun n=>B C n*z^n) (z/(1-z^2)) := by
  let f := fun n : ℕ=>B C n*z^n
  have hf : Summable f := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one hz hz1)
    intro n
    change ‖B C n*z^n‖≤z^n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _),(edge_anti C h n).1]
    split <;> simp [pow_nonneg hz]
  have hfn0 : f 0=0 := by simp [f,B,K_zero]
  have hfn1 : f 1=z := by simp [f,(edge_anti C h 1).1]
  have hshift := (summable_nat_add_iff 1).2 hf
  have hrec (n : ℕ) : f (n+2)=z^2*f n := by
    change B C ((n+1)+1)*z^(n+2)=z^2*(B C n*z^n)
    rw [edge_anti_B C h,edge_anti_B C h,pow_add]
    ring
  have he : (∑' n,f (n+2))=z^2*(∑' n,f n) := by simp_rw [hrec,tsum_mul_left]
  have H := hf.tsum_eq_zero_add
  have H' := hshift.tsum_eq_zero_add
  change (∑' n,f (n+1))=f 1+(∑' n,f (n+2)) at H'
  rw [hfn0,zero_add,H',hfn1,he] at H
  have hD : 0<1-z^2 := by nlinarith
  have e : (∑' n,f n)=z/(1-z^2) := (eq_div_iff hD.ne').2 (by linarith)
  rw [←e]; exact hf.hasSum

theorem all_coins_GF (C : Coin) (z : ℝ) (hz : 0≤z) (hz1 : z<1) :
    let r := ‖C.C 0 0‖
    let s := Real.sqrt (1-r^2)
    HasSum (fun n=>A C n*z^n) (z/(1-z)^2*(1-2*s^2/Real.sqrt (qpoly r z))) ∧
    HasSum (fun n=>B C n*z^n) (z/(1-z)^2*(1-2*s^2*z/Real.sqrt (qpoly r z))) := by
  dsimp only
  let r := ‖C.C 0 0‖
  let s := Real.sqrt (1-r^2)
  change HasSum (fun n=>A C n*z^n) (z/(1-z)^2*(1-2*s^2/Real.sqrt (qpoly r z))) ∧
    HasSum (fun n=>B C n*z^n) (z/(1-z)^2*(1-2*s^2*z/Real.sqrt (qpoly r z)))
  have hr0 : 0≤r := norm_nonneg _
  have hr1 : r≤1 := by have H := (gauge_norms C).1; dsimp [r]; nlinarith [sq_nonneg ‖C.C 0 1‖]
  by_cases he0 : r=0
  · have hb := anti_B_GF C he0 z hz hz1
    have ha : HasSum (fun n=>A C n*z^n) (-(z/(1-z^2))) :=
      hb.neg.congr_fun (fun n=>by rw [(edge_anti C he0 n).2,neg_mul])
    have Hs : s=1 := by simp [s,he0]
    have hq : qpoly r z=(1+z)^2 := by simp [qpoly,he0]; ring
    rw [Hs,hq,Real.sqrt_sq (by linarith : 0≤1+z)]
    constructor
    · convert ha using 1
      field_simp [show 1-z≠0 by linarith,show 1+z≠0 by linarith,show 1-z^2≠0 by nlinarith]
      ring
    · convert hb using 1
      field_simp [show 1-z≠0 by linarith,show 1+z≠0 by linarith,show 1-z^2≠0 by nlinarith]
      ring
  by_cases he1 : r=1
  · have hg := hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_nonneg hz] : ‖z‖<1)
    have ha : HasSum (fun n=>A C n*z^n) (z/(1-z)^2) := hg.congr_fun (fun n=>by rw [(edge_diagonal C he1 n).1])
    have hb : HasSum (fun n=>B C n*z^n) (z/(1-z)^2) := hg.congr_fun (fun n=>by rw [(edge_diagonal C he1 n).2])
    have hs0 : s=0 := by simp [s,he1]
    rw [hs0]
    simpa using And.intro ha hb
  · have hr : 0<r := lt_of_le_of_ne hr0 (Ne.symm he0)
    have hr' : r<1 := lt_of_le_of_ne hr1 he1
    have hs : 0<s := Real.sqrt_pos.2 (by nlinarith)
    have h : r^2+s^2=1 := by dsimp [s]; rw [Real.sq_sqrt (by nlinarith : 0≤1-r^2)]; ring
    have ha := sum_A_real r s h hr0 hr' z hz hz1
    have hb := sum_B_real r s h hr0 hr' z hz hz1
    exact ⟨ha.congr_fun (fun n=>by rw [(gauge_AB C r s h hr hs rfl rfl n).1]),
      hb.congr_fun (fun n=>by rw [(gauge_AB C r s h hr hs rfl rfl n).2])⟩
end KNS
