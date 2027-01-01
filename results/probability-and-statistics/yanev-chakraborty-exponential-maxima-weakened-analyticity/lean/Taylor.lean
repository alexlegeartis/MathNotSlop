import Germ
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace Maxima

-- Scalar specialization of the usual Taylor polynomial. The direct induction below
-- follows Mathlib.Analysis.Calculus.Taylor, Moritz Doll (2022), Apache-2.0.
def coeff (f : ℝ → ℝ) (s : Set ℝ) (i : ℕ) : ℝ :=
  iteratedDerivWithin i f s 0 / i.factorial

def poly (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), coeff f s i*x^i

theorem poly_zero (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) :
    poly f s n 0 = f 0 := by
  unfold poly
  rw [Finset.sum_eq_single 0]
  · simp [coeff]
  · intro j hj hj0; simp [zero_pow hj0]
  · simp

theorem poly_deriv (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (poly f s (n+1)) (poly (derivWithin f s) s n x) x := by
  change HasDerivAt (fun x => ∑ i ∈ Finset.range (n+1+1), coeff f s i*x^i) _ x
  have hh (i : ℕ) : HasDerivAt (fun x => coeff f s i*x^i)
      (coeff f s i * ((i:ℝ)*x^(i-1)*1)) x :=
    ((hasDerivAt_id x).pow i).const_mul _
  apply (HasDerivAt.fun_sum (fun i _ => hh i)).congr_deriv
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
  unfold poly
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Nat.succ_sub_one,mul_one,coeff,← iteratedDerivWithin_succ',Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  have h1 : (i:ℝ)+1≠0 := by positivity
  have h2 : (i.factorial:ℝ)≠0 := by positivity
  field_simp

theorem little_taylor {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A) {n : ℕ}
    (hf : ContDiffOn ℝ n f (Icc 0 A)) :
    (fun x => f x-poly f (Icc 0 A) n x) =o[𝓝[Icc 0 A] 0] (fun x => x^n) := by
  have hmem : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.le⟩
  have hs := uniqueDiffOn_Icc hA
  induction n generalizing f with
  | zero =>
    have hh (x : ℝ) : poly f (Icc 0 A) 0 x = f 0 := by simp [poly,coeff]
    simp only [hh,pow_zero,Asymptotics.isLittleO_one_iff]
    rw [tendsto_sub_nhds_zero_iff]
    exact hf.continuousOn.continuousWithinAt hmem
  | succ n ih =>
    have hdf : ContDiffOn ℝ n (derivWithin f (Icc 0 A)) (Icc 0 A) :=
      hf.derivWithin hs (by exact_mod_cast (show n+1 ≤ n+1 by omega))
    have hz := ih hdf
    have hh (x : ℝ) (hx : x∈Icc 0 A) :
        HasDerivWithinAt (fun t => f t-poly f (Icc 0 A) (n+1) t)
          (derivWithin f (Icc 0 A) x-poly (derivWithin f (Icc 0 A)) (Icc 0 A) n x) (Icc 0 A) x :=
      ((hf.differentiableOn (by simp) x hx).hasDerivWithinAt).sub
        (poly_deriv f (Icc 0 A) n x).hasDerivWithinAt
    have hz' := (convex_Icc 0 A).isLittleO_pow_succ_real hmem hh
      (by simpa only [sub_zero] using hz)
    simpa only [sub_zero,poly_zero,sub_self] using hz'

theorem taylor_small {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A) {n : ℕ}
    (hf : ContDiffOn ℝ n f (Icc 0 A)) :
    SmallAt (fun x => f x-poly f (Icc 0 A) n x) n := by
  intro ε he
  have h := (little_taylor hA hf).bound he
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨min δ A,by positivity,?_⟩
  intro x hx hxd
  have hball : x ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos hx]
    exact hxd.trans_le (min_le_left _ _)
  have he' := hh ⟨hball,show x∈Icc (0:ℝ) A from ⟨hx.le,(hxd.trans_le (min_le_right _ _)).le⟩⟩
  change ‖f x-poly f (Icc 0 A) n x‖ ≤ ε*‖x^n‖ at he'
  simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.le n)] using he'

theorem taylor_all {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A) {K : ℕ}
    (hf : ContDiffOn ℝ K f (Icc 0 A)) :
    ∀ j ≤ K, SmallAt (fun x => f x-∑ i ∈ Finset.range (j+1), coeff f (Icc 0 A) i*x^i) j := by
  intro j hj
  exact taylor_small hA (hf.of_le (by exact_mod_cast hj))

end Maxima
