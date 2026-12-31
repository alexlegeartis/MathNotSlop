import BallMetric
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace Polynomial
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev JetPair (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := C(K H,ℂ) × A H
def generator (h : H) : JetPair H := (ev h,make 0 h)
def P (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Subalgebra ℂ (JetPair H) :=
  Algebra.adjoin ℂ (range generator)
theorem generator_mem (h : H) : generator h∈P H := Algebra.subset_adjoin (mem_range_self h)
theorem scalar_algMap (c : ℂ) : scalar (algebraMap ℂ (A H) c)=c := rfl
theorem vec_algMap (c : ℂ) : vec (algebraMap ℂ (A H) c)=0 := rfl
def JetProp (p : JetPair H) : Prop :=
  ∀ f : K H, ∃ pol : Polynomial ℂ,
    (∀ z : ℂ, ∀ hz : ‖z‖≤1, pol.eval z=p.1 (radial f z hz)) ∧
    pol.coeff 0=scalar p.2 ∧ pol.coeff 1=f.val (vec p.2)
theorem jet_prop (p : JetPair H) (hp : p∈P H) : JetProp p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨h,rfl⟩ := hx
    intro f
    refine ⟨Polynomial.C (f.val h)*Polynomial.X,?_,?_,?_⟩
    · intro z hz
      simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,generator,ev_apply,radial_apply]
      ring
    · simp [generator]
    · simp [generator,Polynomial.coeff_C_mul]
  | algebraMap c =>
    intro f
    refine ⟨Polynomial.C c,?_,?_,?_⟩
    · intro z hz
      rw [Polynomial.eval_C]; rfl
    · change (Polynomial.C c).coeff 0=scalar (algebraMap ℂ (A H) c)
      rw [Polynomial.coeff_C_zero,scalar_algMap]
    · change (Polynomial.C c).coeff 1=f.val (vec (algebraMap ℂ (A H) c))
      rw [vec_algMap,ball_zero]
      simp
  | add x y hx hy hx' hy' =>
    intro f
    obtain ⟨p,hp,hp0,hp1⟩ := hx' f
    obtain ⟨q,hq,hq0,hq1⟩ := hy' f
    refine ⟨p+q,?_,?_,?_⟩
    · intro z hz
      simp [hp z hz,hq z hz]
    · simp [hp0,hq0]
    · simp [hp1,hq1,ball_add]
  | mul x y hx hy hx' hy' =>
    intro f
    obtain ⟨p,hp,hp0,hp1⟩ := hx' f
    obtain ⟨q,hq,hq0,hq1⟩ := hy' f
    refine ⟨p*q,?_,?_,?_⟩
    · intro z hz
      simp [hp z hz,hq z hz]
    · simp [hp0,hq0]
    · simp [Polynomial.mul_coeff_one,hp0,hq0,hp1,hq1,ball_add,ball_smul,mul_comm]
/-- Classical Cauchy coefficient estimate at radius 1 for complex polynomials.
This explicit generic external premise does not mention any ideal topology
or any uniform algebra constructed here. -/
def CauchyCoeff : Prop := ∀ (p : Polynomial ℂ) (n : ℕ) (M : ℝ), 0≤M →
  (∀ z : ℂ, ‖z‖≤1 → ‖p.eval z‖≤M) → ‖p.coeff n‖≤M
theorem jet_bound (hc : CauchyCoeff) (p : JetPair H) (hp : p∈P H) : ‖p.2‖≤2*‖p.1‖ := by
  have H (f : K H) : ‖scalar p.2‖≤‖p.1‖ ∧ ‖f.val (vec p.2)‖≤‖p.1‖ := by
    obtain ⟨pol,hpol,h0,h1⟩ := jet_prop p hp f
    have hb (z : ℂ) (hz : ‖z‖≤1) : ‖pol.eval z‖≤‖p.1‖ := by
      rw [hpol z hz]
      exact ContinuousMap.norm_coe_le_norm _ _
    exact ⟨h0 ▸ hc pol 0 _ (norm_nonneg _) hb,h1 ▸ hc pol 1 _ (norm_nonneg _) hb⟩
  have hs := (H zeroK).1
  have hv : ‖vec p.2‖≤‖p.1‖ := by
    rw [← ev_norm (vec p.2)]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun f => (H f).2
  rw [A_norm]
  linarith
end
end Beckhoff
