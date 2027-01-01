import Construction
import ExamplesData
import Exponent
open Set Filter Topology
namespace Kirchhoff
noncomputable section

/-- The excluded algebraic condition of source (3.2) fails exactly when
both of its nonnegative terms vanish. -/
def Degenerate {n:ℕ} (lam a b:Vec n) (m:ℝ→ℝ) : Prop :=
  dotA lam a b=0 ∧ energy lam b=m (energy lam a)*normA2 lam a

/-- Exact two-dimensional counterexample: common initial conditions in
distinct eigenspaces, positive global 1/3-Hölder m and analytic branches. -/
theorem counterexample2 (H:PolynomialIVP) :
    ∃ (W:Nonunique lam2 a2 b2) (C:ℝ), 0<C ∧ Holder W.m C (1/3) ∧
      (∀ i,0<lam2 i) ∧ eig lam2 a2 4 ∧ eig lam2 b2 1 ∧
      (¬∃ e,eig lam2 a2 e ∧ eig lam2 b2 e) ∧ Degenerate lam2 a2 b2 W.m := by
  obtain ⟨U⟩:=departing_exists H lam2 a2 b2 1
  obtain ⟨W,C,hC,h⟩:=construct (k:=1) (by decide)
    (by rw [ex2_normA2]; norm_num) U V2 (fun t _=>ex2_base t) ex2_base_limit
  refine ⟨W,C,hC,?_,ex2_positive,ex2_eig_a,ex2_eig_b,ex2_no_common,?_⟩
  · convert h using 2 <;> norm_num
  · exact ⟨ex2_dot,by rw [ex2_kinetic,W.m0,ex2_normA2,one_mul]⟩

/-- Four-dimensional strengthening: every positive subunit Hölder exponent,
neither initial vector an eigenvector. The same data are used for all α. -/
theorem counterexample4 (H:PolynomialIVP) (alpha:ℝ) (ha:0<alpha) (ha1:alpha<1) :
    ∃ (W:Nonunique lam4 a4 b4) (C:ℝ), 0<C ∧ Holder W.m C alpha ∧
      (∀ i,0<lam4 i) ∧ (∀ e,¬eig lam4 a4 e) ∧ (∀ e,¬eig lam4 b4 e) ∧
      Degenerate lam4 a4 b4 W.m := by
  obtain ⟨k,hk,hb,hb1⟩:=Departure.choose_exponent ha ha1 0
  obtain ⟨U⟩:=departing_exists H lam4 a4 b4 k
  obtain ⟨W,C,hC,h⟩:=construct hk (by rw [ex4_normA2]; norm_num)
    U V4 (fun t _=>ex4_base t) (ex4_base_limit k)
  refine ⟨W,max C W.M,hC.trans_le (le_max_left _ _),?_,ex4_positive,ex4_no_eig_a,ex4_no_eig_b,?_⟩
  · exact Departure.downgrade ha hb.le hC.le W.bounds h
  · exact ⟨ex4_dot,by rw [ex4_kinetic,W.m0,ex4_normA2,one_mul]⟩

/-- Explicit source modulus ω(s)=s^α and weight φ(s)=1+s for nonnegative s. -/
theorem source_modulus (alpha:ℝ) (ha:0<alpha) (ha1:alpha≤1) :
    ContinuousOn (fun s:ℝ=>s^alpha) (Ici 0) ∧ (0:ℝ)^alpha=0 ∧
    (∀ s:ℝ,0≤s→0≤s^alpha) ∧ MonotoneOn (fun s:ℝ=>s^alpha) (Ici 0) ∧
    (∀ s t:ℝ,0≤s→0≤t→(s+t)^alpha≤s^alpha+t^alpha) ∧
    (∀ s:ℝ,0<s→s*(1/s)^alpha≤1+s) ∧ (∀ s:ℝ,0≤s→1≤1+s) := by
  refine ⟨(Real.continuous_rpow_const ha.le).continuousOn,Real.zero_rpow ha.ne',
    fun s hs=>Real.rpow_nonneg hs _,?_,?_,?_,?_⟩
  · intro s hs t ht hst
    exact Real.rpow_le_rpow hs hst ha.le
  · intro s t hs ht; exact Departure.modulus_subadd ha ha1 hs ht
  · intro s hs; exact Departure.modulus_scale ha ha1 hs
  · intro s hs; linarith
end
end Kirchhoff
