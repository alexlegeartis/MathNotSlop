import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
open Set MeasureTheory
namespace QiScalar
noncomputable section
def joint (g : ℝ → ℝ) (x : ℝ × ℝ) := ∫ v in (0:ℝ)..1, g ((1-v)*x.1+v*x.2)
lemma joint_convex {S : Set ℝ} {g : ℝ → ℝ} (hc : Continuous g) (h : ConvexOn ℝ S g) :
    ConvexOn ℝ (S ×ˢ S) (joint g) := by
  refine ⟨h.1.prod h.1,?_⟩
  intro x hx y hy a b ha hb hab
  let f := fun (p : ℝ × ℝ) (v : ℝ) => g ((1-v)*p.1+v*p.2)
  have cf (p) : Continuous (f p) := by unfold f; fun_prop
  have ia : IntervalIntegrable (fun v => a*f x v) volume 0 1 :=
    (continuous_const.mul (cf x)).intervalIntegrable _ _
  have ib : IntervalIntegrable (fun v => b*f y v) volume 0 1 :=
    (continuous_const.mul (cf y)).intervalIntegrable _ _
  change (∫ v in (0:ℝ)..1, f (a • x + b • y) v) ≤
    a*(∫ v in (0:ℝ)..1, f x v)+b*(∫ v in (0:ℝ)..1, f y v)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ia ib]
  refine intervalIntegral.integral_mono_on zero_le_one ((cf _).intervalIntegrable _ _) (ia.add ib) ?_
  intro v hv
  have mem (p : ℝ × ℝ) (hp : p ∈ S ×ˢ S) : (1-v)*p.1+v*p.2 ∈ S :=
    h.1 hp.1 hp.2 (sub_nonneg.mpr hv.2) hv.1 (by ring)
  have e := h.2 (mem x hx) (mem y hy) ha hb hab
  simp only [smul_eq_mul] at e
  dsimp [f,smul_eq_mul]
  convert e using 1 <;> congr 1 <;> ring
lemma joint_concave {S : Set ℝ} {g : ℝ → ℝ} (hc : Continuous g) (h : ConcaveOn ℝ S g) :
    ConcaveOn ℝ (S ×ˢ S) (joint g) := by
  have eq : joint (-g) = -joint g := by
    funext x; simp [joint,intervalIntegral.integral_neg]
  rw [← neg_convexOn_iff,← eq]
  exact joint_convex hc.neg (neg_convexOn_iff.mpr h)
end
end QiScalar
