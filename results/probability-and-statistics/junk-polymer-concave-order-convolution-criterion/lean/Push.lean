import Finite
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open scoped BigOperators Topology
open Filter Set Function Finset
namespace Junk
noncomputable section

def fiber {A B : Type*} [DecidableEq B] (g : A→B) (p : Law A) (b : B) : A→ℝ :=
  fun i => if g i=b then p i else 0

theorem fiber_nonneg {A B : Type*} [DecidableEq B] (g : A→B) (p : Law A) (b : B) (i : A) :
    0≤fiber g p b i := by
  unfold fiber; split <;> simp [p.nonneg]

theorem fiber_summable {A B : Type*} [DecidableEq B] (g : A→B) (p : Law A) (b : B) :
    Summable (fiber g p b) :=
  p.summable.of_nonneg_of_le (fiber_nonneg g p b) (fun i => by unfold fiber; split <;> simp [p.nonneg])

def push {A B : Type*} [Fintype B] [DecidableEq B] (g : A→B) (p : Law A) : Law B where
  mass b := ∑' i, fiber g p b i
  nonneg b := tsum_nonneg (fiber_nonneg g p b)
  summable := Summable.of_finite
  total := by
    rw [tsum_fintype,← Summable.tsum_finsetSum]
    · convert p.total using 1
      congr
      funext i
      simp [fiber,Finset.sum_ite_eq']
    · intro b _; exact fiber_summable g p b

theorem push_apply {A B : Type*} [Fintype B] [DecidableEq B] (g : A→B) (p : Law A) (b : B) :
    push g p b=∑' i, fiber g p b i := rfl

theorem push_weighted {A B : Type*} [Fintype B] [DecidableEq B] (g : A→B) (p : Law A)
    (f : B→ℝ) : ∑' i, p i*f (g i) = ∑ b, push g p b*f b := by
  simp only [push_apply,← (fiber_summable g p _).tsum_mul_right]
  rw [← Summable.tsum_finsetSum]
  · congr 1
    funext i
    simp [fiber,ite_mul,Finset.sum_ite_eq']
  · intro b _; exact (fiber_summable g p b).mul_right _

def residue (N : ℕ) [NeZero N] (p : Law ℤ) : Law (ZMod N) := push (fun k : ℤ => (k:ZMod N)) p

theorem residue_conv (N : ℕ) [NeZero N] (q : Law ℤ) (r : Law (ZMod N)) (k : ℤ) :
    conv (residue N q) r (k:ZMod N) = ∑' i : ℤ, q i * r ((k-i:ℤ):ZMod N) := by
  unfold conv residue
  rw [tsum_fintype,← push_weighted (fun k : ℤ => (k:ZMod N)) q (fun a => r ((k:ZMod N)-a))]
  congr 1; funext i; simp

theorem cast_eq_of_abs_lt {N : ℕ} {i j : ℤ} (h : |j-i|<(N:ℤ)) (e : (i:ZMod N)=(j:ZMod N)) :
    i=j := by
  have H := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub i j N).mp e) h
  omega

theorem residue_pos_has_rep {N : ℕ} [NeZero N] (p : Law ℤ) {b : ZMod N}
    (h : 0<residue N p b) : ∃ k : ℤ, 0<p k ∧ (k:ZMod N)=b := by
  by_contra! h'
  have H (k : ℤ) : fiber (fun k : ℤ => (k:ZMod N)) p b k=0 := by
    unfold fiber
    split
    · rename_i e; exact le_antisymm (le_of_not_gt (fun hp => h' k hp e)) (p.nonneg k)
    · rfl
  change 0<∑' i, fiber (fun k : ℤ => (k:ZMod N)) p b i at h
  simp [H] at h

theorem residue_eq_on_inj_support {N : ℕ} [NeZero N] (p : Law ℤ) {S : Set ℤ}
    (hs : ∀ i∉S, p i=0) (hinj : InjOn (fun k : ℤ => (k:ZMod N)) S)
    {k : ℤ} (hk : k∈S) :
    residue N p (k:ZMod N)=p k := by
  classical
  change (∑' i, fiber (fun k : ℤ => (k:ZMod N)) p (k:ZMod N) i)=p k
  rw [tsum_eq_single k]
  · simp [fiber]
  · intro i hi
    by_cases h : i∈S
    · have h' : (i:ZMod N) ≠ (k:ZMod N) := fun e => hi (hinj h hk e)
      simp [fiber,h']
    · simp [fiber,hs i h]

/-- Compact product of coordinate intervals. -/
abbrev Cube := ℤ → Set.Icc (0:ℝ) 1

/-- Uniformly dominated weighted series is continuous on the compact cube. -/
theorem continuous_weighted (q : Law ℤ) :
    Continuous (fun r : Cube => ∑' i, q i * (r i : ℝ)) := by
  refine continuous_tsum (f := fun i (r : Cube) => q i * (r i : ℝ)) ?_ q.summable ?_
  · intro i
    exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
  · intro i r
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (q.nonneg i) (r i).property.1)]
    exact mul_le_of_le_one_right (q.nonneg i) (r i).property.2

theorem continuous_conv (q : Law ℤ) (k : ℤ) :
    Continuous (fun r : Cube => ∑' i, q i * (r (k-i) : ℝ)) := by
  refine continuous_tsum (f := fun i (r : Cube) => q i * (r (k-i) : ℝ)) ?_ q.summable ?_
  · intro i
    exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply (k-i)))
  · intro i r
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (q.nonneg i) (r (k-i)).property.1)]
    exact mul_le_of_le_one_right (q.nonneg i) (r (k-i)).property.2

theorem eventually_cast_eq_iff (i j : ℤ) :
    ∀ᶠ n : ℕ in atTop, ((i:ZMod (n+1))=(j:ZMod (n+1))) ↔ i=j := by
  obtain ⟨m,hm⟩ := exists_nat_gt |j-i|
  filter_upwards [eventually_ge_atTop m] with n hn
  constructor
  · intro e; exact cast_eq_of_abs_lt (by omega) e
  · intro e; rw [e]

def deltaCube (k : ℤ) : Cube := fun i =>
  ⟨if i=k then 1 else 0, by split <;> norm_num⟩

def resCube (N : ℕ) (k : ℤ) : Cube := fun i =>
  ⟨if (i:ZMod N)=(k:ZMod N) then 1 else 0, by
    classical
    split <;> norm_num⟩

theorem resCube_tendsto (k : ℤ) : Tendsto (fun n => resCube (n+1) k) atTop (𝓝 (deltaCube k)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cast_eq_iff i k] with n hn
  apply Subtype.ext
  symm
  change (if (i:ZMod (n+1))=(k:ZMod (n+1)) then (1:ℝ) else 0) = (if i=k then 1 else 0)
  simp only [hn]

theorem residue_tendsto (p : Law ℤ) (k : ℤ) :
    Tendsto (fun n => residue (n+1) p (k:ZMod (n+1))) atTop (𝓝 (p k)) := by
  have H := ((continuous_weighted p).tendsto (deltaCube k)).comp (resCube_tendsto k)
  have he (n : ℕ) : (∑' i, p i * (resCube (n+1) k i:ℝ))=residue (n+1) p (k:ZMod (n+1)) := by
    change (∑' i, p i * (if (i:ZMod (n+1))=(k:ZMod (n+1)) then 1 else 0))=_
    simp only [residue,push_apply,fiber,mul_ite,mul_one,mul_zero]
  have hk : (∑' i, p i * (deltaCube k i:ℝ))=p k := by
    simp [deltaCube,mul_ite]
  simp only [Function.comp_def,he,hk] at H
  exact H

end
end Junk

