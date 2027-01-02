import ZeroSet
import Known
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.RCLike
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
namespace DG

/-- Finite-zero case of Hadamard factorization, order strictly below two
    (McMullen, Advanced Complex Analysis, Theorem 3.16, section 3). -/
def HadamardInput : Prop :=
  ∀ f : ℂ→ℂ, AnalyticOnNhd ℂ f univ → f 0 ≠ 0 → {z | f z=0}.Finite →
    (∃ s C K : ℝ, 0<s ∧ s<2 ∧ 0<C ∧ 0<K ∧ ∀ z : ℂ, ‖f z‖ ≤ C*Real.exp (K*‖z‖^s)) →
    ∃ P : Polynomial ℂ, ∃ a b : ℂ, P ≠ 0 ∧ ∀ z, f z = P.eval z*Complex.exp (a*z+b)

theorem no_poly_decay (f : ℂ→ℂ) (hf : f 0 ≠ 0) (he : ∀ z, f (-z)=f z)
    (hd : Tendsto (fun t : ℝ => f (t:ℂ)) atTop (𝓝 0)) {P : Polynomial ℂ} {a b : ℂ}
    (h : ∀ z, f z = P.eval z * Complex.exp (a*z+b)) : False := by
  let Q : Polynomial ℂ := P * P.comp (-X) * C (Complex.exp (2*b))
  have E (z : ℂ) : Q.eval z = f z*f (-z) := by
    simp only [Q,eval_mul,eval_comp,eval_neg,eval_X,eval_C,h]
    calc
      P.eval z*P.eval (-z)*Complex.exp (2*b) =
        P.eval z*P.eval (-z)*Complex.exp ((a*z+b)+(a*(-z)+b)) := by congr 1 <;> ring
      _ = _ := by rw [Complex.exp_add]; ring
  have hQ : Q.eval 0 ≠ 0 := by rw [E,neg_zero]; exact mul_ne_zero hf hf
  have ht : Tendsto (fun t : ℝ => Q.eval (t:ℂ)) atTop (𝓝 0) := by
    have H := hd.mul hd
    rw [zero_mul] at H
    exact H.congr' (Eventually.of_forall fun t => by
      change f (t:ℂ)*f (t:ℂ) = Q.eval (t:ℂ)
      rw [E,he])
  by_cases hp : 0<Q.degree
  · have hn := Q.tendsto_norm_atTop hp
      (show Tendsto (fun t : ℝ => ‖(t:ℂ)‖) atTop atTop from by
        simpa only [Complex.norm_real,Real.norm_eq_abs] using tendsto_abs_atTop_atTop)
    have hzero := ht.norm
    rw [norm_zero] at hzero
    obtain ⟨t,h1,h2⟩ := ((hn.eventually (eventually_ge_atTop (1:ℝ))).and
      (hzero.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))).exists
    exact (not_lt_of_ge h1) h2
  · have hC : Q=C (Q.coeff 0) := Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hp)
    rw [hC] at ht hQ
    simp only [eval_C] at ht hQ
    exact hQ (tendsto_nhds_unique tendsto_const_nhds ht)

theorem nonreal_zero (A : TailInput) (H : HadamardInput) {p : ℝ}
    (hp : 2<p) (he : ¬EvenOrder p) : ∃ z : ℂ, F p 1 z=0 ∧ z.im ≠ 0 := by
  by_contra! hh
  have hf0 : F p 1 0 ≠ 0 := F_zero_ne (by linarith : 0<p) zero_lt_one
  have rr := r_bounds hp
  obtain ⟨P,a,b,_,h⟩ := H (F p 1) (F_entire hp) hf0 (all_real_finite A hp he hh)
    ⟨r p,mass p (1/2),1,by linarith [rr.1],rr.2,mass_pos (by linarith : 0<p) (by norm_num),
      zero_lt_one,fun z => by simpa only [one_mul] using F_growth hp z⟩
  exact no_poly_decay (F p 1) hf0 (F_even p 1) (F_decay A hp) h

theorem mixed_noneven_even (A : TailInput) (H : HadamardInput) (R : PolyaInput)
    {p q b : ℝ} (hp : 2<p) (hq : 2<q) (hb : 0<b) (hpE : ¬ EvenOrder p) (hqE : EvenOrder q)
    (hz : ∀ z : ℂ, F p 1 z=0 → F q 1 ((b:ℂ)*z)=0) : False := by
  obtain ⟨z,hz0,hzi⟩ := nonreal_zero A H hp hpE
  have hh := even_real_zeros R hq hqE _ (hz z hz0)
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hh
  exact (mul_ne_zero hb.ne' hzi) hh
end DG
