import Intervals
import DenseMap
import KernelDim
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
namespace BMR
open MeasureTheory TopologicalSpace
open scoped ENNReal
noncomputable section

/-- Odell, The Banach Space Lp, PDF p.6: norm-one complemented span of a
normalized disjoint sequence. Use the specified coefficient projection
sign(v_n)|v_n|^(p-1) (zero off its support also for p=1), hence the last
annihilation property. The theorem is an explicit classical input. -/
def DisjointProjectionInput (p : ℝ≥0∞) [Fact (1≤p)] : Prop :=
  p ≠ ∞ → ∀ v : ℕ → RealLp p, (∀ n, ‖v n‖=1) →
    Pairwise (fun i j => ∀ᵐ x ∂unitMeasure, v i x=0 ∨ v j x=0) →
    ∃ (J : SeqLp p →L[ℝ] RealLp p) (P : RealLp p →L[ℝ] SeqLp p),
      Function.LeftInverse P J ∧ (∀ n, J (lp.single p n 1)=v n) ∧
      (∀ g : RealLp p, (∀ n, ∀ᵐ x ∂unitMeasure, v n x=0 ∨ g x=0) → P g=0)

/-- Ovsepian–Pełczyński theorem (normalized formulation). No assertion about
weak real forms is contained in this premise. -/
def OPInput (p : ℝ≥0∞) [Fact (1≤p)] : Prop :=
  ∀ P : RealLp p →L[ℝ] SeqLp p,
    CompleteSpace P.ker → SeparableSpace P.ker → ¬FiniteDimensional ℝ P.ker → Nonempty (Bio P.ker)

structure SplitData (p : ℝ≥0∞) [Fact (1≤p)] where
  J : SeqLp p →L[ℝ] RealLp p
  P : RealLp p →L[ℝ] SeqLp p
  leftInv : Function.LeftInverse P J
  infinite : ¬FiniteDimensional ℝ P.ker

lemma seq_infinite (p : ℝ≥0∞) [Fact (1≤p)] : ¬FiniteDimensional ℝ (SeqLp p) := by
  intro h
  letI : FiniteDimensional ℝ (SeqLp p) := h
  let L : SeqLp p →ₗ[ℝ] (ℕ→ℝ) :=
    { toFun := fun x => x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let v : ℕ → SeqLp p := fun i => lp.single p i 1
  have heq : L ∘ v = (fun i : ℕ => Pi.single i (1:ℝ)) := rfl
  have H0 : LinearIndependent ℝ (L ∘ v) := by
    rw [heq]
    exact Pi.linearIndependent_single_one ℕ ℝ
  have H : LinearIndependent ℝ v := LinearIndependent.of_comp L H0
  exact Module.Finite.not_linearIndependent_of_infinite v H

lemma disjoint_system (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠∞)
    (a : ℝ) (ha : 0≤a) (ha' : a≤1/2) :
    (∀ n, ‖normalized p a n‖=1) ∧
    Pairwise (fun i j => ∀ᵐ x ∂unitMeasure, normalized p a i x=0 ∨ normalized p a j x=0) :=
  ⟨normalized_norm p hp ha ha', fun i j h => normalized_disjoint p a a i j (cell_pairwise a h)⟩

lemma split_data (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠∞)
    (O : DisjointProjectionInput p) : Nonempty (SplitData p) := by
  have H0 := disjoint_system p hp 0 (by norm_num) (by norm_num)
  have H1 := disjoint_system p hp (1/2) (by norm_num) (by norm_num)
  obtain ⟨J,P,hJP,hJ,hP⟩ := O hp (normalized p 0) H0.1 H0.2
  obtain ⟨J₂,P₂,hJP₂,hJ₂,hP₂⟩ := O hp (normalized p (1/2)) H1.1 H1.2
  have Hkill : ∀ n, P (J₂ (lp.single p n 1))=0 := by
    intro n
    rw [hJ₂]
    exact hP _ (fun j => normalized_disjoint p 0 (1/2) j n (cell_opposite j n))
  have Hcomp : P.comp J₂ = 0 := by
    apply lp.ext_continuousLinearMap hp
    intro n
    apply ContinuousLinearMap.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, ContinuousLinearMap.zero_apply]
    have Hs : (lp.single p n a : SeqLp p) = a • (lp.single p n 1 : SeqLp p) := by
      simpa only [smul_eq_mul,mul_one] using (lp.single_smul (E := fun _ : ℕ => ℝ) p n a (1:ℝ))
    rw [Hs,map_smul,map_smul,Hkill,smul_zero]
  have H (x : SeqLp p) : P (J₂ x)=0 := congrArg (fun f : SeqLp p →L[ℝ] SeqLp p => f x) Hcomp
  exact ⟨⟨J,P,hJP,kernel_infinite P J₂ hJP₂.injective H (seq_infinite p)⟩⟩

lemma kernel_separable (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠∞)
    (P : RealLp p →L[ℝ] SeqLp p) : SeparableSpace P.ker := by
  letI : Fact (p≠∞) := ⟨hp⟩
  infer_instance

end
end BMR
