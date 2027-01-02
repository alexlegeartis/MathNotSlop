import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Real
import Model
import Profile
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open scoped ENNReal
open MeasureTheory Set
namespace ER

abbrev Seq := ℕ → ℕ
noncomputable def bw (n k : ℕ) : ℝ := (n.choose k : ℝ) / (2:ℝ)^n
noncomputable def nbMass (k j : ℕ) : ℝ :=
  if k=0 then (if j=0 then 1 else 0) else
    ((k+j-1).choose j : ℝ)/(2:ℝ)^(k+j)

def chainLaw (P : Measure Seq) (imm k : ℕ) : Prop :=
  IsProbabilityMeasure P ∧ ∀ (n : ℕ) (u : Fin (n+1) → ℕ),
    P.real {w | ∀ i : Fin (n+1), w i.val = u i} =
    if u 0 = k then ∏ i : Fin n, nbMass (u i.castSucc + imm) (u i.succ) else 0

def pref (m : ℕ) (w : Seq) : Fin (m+1) → ℕ := fun i => w i.val

def shiftSeq (m : ℕ) (w : Seq) : Seq := fun i => w (m+i)

/-- Independent Bernoulli rows supply the binomial row count and independent
negative-binomial transition maps. The two-state-region chain uses one
immigrant in its first m transitions and no immigrants after that.
This joint-law interface is for arbitrary coordinate streams and arbitrary
measurable tests; its finite-dimensional version is the ordinary
independent-rows Markov chain construction. -/
structure RowInput where
  Y : ℕ → Measure Seq
  Z : ℕ → Measure Seq
  Ylaw : ∀ k, chainLaw (Y k) 0 k
  Zlaw : ∀ k, chainLaw (Z k) 1 k
  joint : ∀ (ν : Measure Stack), IsProbabilityMeasure ν → StackFair ν →
    ∀ (a : ℤ) (L R : ℕ → ℤ),
      Function.Injective L → Function.Injective R →
      (∀ i j, L i ≠ R j) → (∀ i, L i ≠ a) → (∀ i, R i ≠ a) →
      ∀ (n k m l : ℕ) (U W : Set Seq) (V : Set (Fin (m+1) → ℕ)),
        MeasurableSet U → MeasurableSet W → MeasurableSet V →
        ν.real {s |
          scount s a false n = k ∧
          chain s R false (fun _ => 0) (n-k) ∈ U ∧
          pref m (chain s L true (fun i => if i < m then 1 else 0) k) ∈ V ∧
          chain s L true (fun i => if i < m then 1 else 0) k m = l ∧
          shiftSeq m (chain s L true (fun i => if i < m then 1 else 0) k) ∈ W} =
        bw n k * (Y (n-k)).real U *
          (Z k).real {w | pref m w ∈ V ∧ w m = l} * (Y l).real W

lemma bw_nonneg (n k : ℕ) : 0 ≤ bw n k := by unfold bw; positivity

lemma leftK_le (s : Stack) (x h : ℕ) : leftK s x h ≤ h-1 := by
  unfold leftK scount; exact (Finset.card_filter_le _ _).trans (by simp)

theorem row_spatial (D : RowInput) (ν : Measure Stack) [IsProbabilityMeasure ν]
    (hf : StackFair ν) (x h k l : ℕ)
    (U W : Set Seq) (V : Set (Fin (x+1) → ℕ))
    (hu : MeasurableSet U) (hw : MeasurableSet W) (hv : MeasurableSet V) :
    ν.real {s | leftK s x h = k ∧ rc s x (h-1-k) ∈ U ∧
      pref x (lc s x k) ∈ V ∧ lc s x k x = l ∧ shiftSeq x (lc s x k) ∈ W} =
    bw (h-1) k * (D.Y (h-1-k)).real U *
      (D.Z k).real {w | pref x w ∈ V ∧ w x = l} * (D.Y l).real W := by
  exact D.joint ν inferInstance hf x
    (fun i => (x:ℤ)-1-(i:ℤ)) (fun i => (x:ℤ)+1+(i:ℤ))
    (by intro i j eq; change (x:ℤ)-1-(i:ℤ)=(x:ℤ)-1-(j:ℤ) at eq; omega) (by intro i j eq; change (x:ℤ)+1+(i:ℤ)=(x:ℤ)+1+(j:ℤ) at eq; omega)
    (by intro i j; omega) (by intro i; omega) (by intro i; omega)
    (h-1) k x l U W V hu hw hv

end ER
