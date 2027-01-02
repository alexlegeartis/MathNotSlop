import PeakProb
import StackMeas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Set MeasureTheory Finset
namespace ER

def terminalS (x h l : ℕ) (p : Bool) : Set Seq :=
  {w | pref x w ∈ BF x h p ∧ w x = l}

lemma terminal_subset (x h l : ℕ) (p : Bool) : terminalS x h l p ⊆ BS x h p := by
  intro w hw
  change pref x w ∈ BF x h p ∧ w x = l at hw
  rw [BS_eq]
  exact hw.1

lemma terminal_sum (D : RowInput) (k x h : ℕ) (p : Bool) :
    (∑ l ∈ range (h+1), (D.Z k).real (terminalS x h l p)) ≤ BP D k x h p := by
  haveI := (D.Zlaw k).1
  have hm : ∀ l ∈ range (h+1), MeasurableSet (terminalS x h l p) := by
    intro l hl
    exact (pref_meas x (BF_meas x h p)).inter
      (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)
  have hd : (↑(range (h+1)) : Set ℕ).PairwiseDisjoint (terminalS x h · p) := by
    intro l hl m hm hne
    apply Set.disjoint_left.mpr
    intro w hL hM
    exact hne (hL.2.symm.trans hM.2)
  rw [← measureReal_biUnion_finset (μ := D.Z k) hd hm]
  exact measureReal_mono (iUnion₂_subset fun l hl => terminal_subset x h l p)

def SE (x h k : ℕ) (p q r : Bool) : Set Stack :=
  {s | leftK s x h = k ∧ A (rc s x (h-1-k)) h p ∧ B (lc s x k) x h q ∧
    aLeft (lc s x k) x h r}

lemma SE_meas (x h k : ℕ) (p q r : Bool) : MeasurableSet (SE x h k p q r) := by
  exact (measurableSet_eq_fun (scount_meas x false (h-1)) measurable_const).inter
    (((rc_meas x (h-1-k)) (AS_meas h p)).inter
      (((lc_meas x k) (BS_meas x h q)).inter
        ((measurable_pi_lambda _ fun i => (measurable_pi_apply (x+i)).comp (lc_meas x k)) (AS_meas h r))))

theorem se_bound (D : RowInput) (ν : Measure Stack) [IsProbabilityMeasure ν]
    (hf : StackFair ν) {x h k : ℕ} (hk : k < h) (p q r : Bool)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ l ≤ h, AP D l h r ≤ c) :
    ν.real (SE x h k p q r) ≤ bw (h-1) k * AP D (h-1-k) h p * BP D k x h q * c := by
  let E := fun l => {s : Stack | leftK s x h = k ∧ rc s x (h-1-k) ∈ AS h p ∧
      pref x (lc s x k) ∈ BF x h q ∧ lc s x k x = l ∧ shiftSeq x (lc s x k) ∈ AS h r}
  have sub : SE x h k p q r ⊆ ⋃ l ∈ range (h+1), E l := by
    intro s hs
    have H := hs.2.2.1
    have hl : lc s x k x ≤ h := by
      by_cases hx : x=0
      · subst x; simp [lc,chain]; omega
      · exact B_terminal _ x h q (Nat.pos_of_ne_zero hx) H
    exact mem_iUnion₂.mpr ⟨lc s x k x,mem_range.mpr (by omega),
      hs.1,hs.2.1,(show pref x (lc s x k) ∈ BF x h q from H),rfl,hs.2.2.2⟩
  have he (l : ℕ) : ν.real (E l) =
      bw (h-1) k * AP D (h-1-k) h p * (D.Z k).real (terminalS x h l q) * AP D l h r :=
    row_spatial D ν hf x h k l (AS h p) (AS h r) (BF x h q) (AS_meas ..) (AS_meas ..) (BF_meas ..)
  calc
    _ ≤ ν.real (⋃ l ∈ range (h+1), E l) := measureReal_mono sub (measure_ne_top ν _)
    _ ≤ ∑ l ∈ range (h+1), ν.real (E l) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ range (h+1), bw (h-1) k * AP D (h-1-k) h p *
      (D.Z k).real (terminalS x h l q) * c := by
        apply Finset.sum_le_sum
        intro l hl
        rw [he]
        apply mul_le_mul_of_nonneg_left (hb l (Nat.le_of_lt_succ (mem_range.mp hl))) _
        exact mul_nonneg (mul_nonneg (bw_nonneg ..) (AP_nonneg ..)) ENNReal.toReal_nonneg
    _ = bw (h-1) k * AP D (h-1-k) h p *
      (∑ l ∈ range (h+1), (D.Z k).real (terminalS x h l q)) * c := by
        rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (terminal_sum D k x h q) (mul_nonneg (bw_nonneg ..) (AP_nonneg ..))) hc

def SP (x h : ℕ) : Set Stack :=
  ⋃ k ∈ range h, SE x h k true false false ∪ SE x h k false true false ∪ SE x h k false false true

lemma SP_meas (x h : ℕ) : MeasurableSet (SP x h) := by
  unfold SP
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    ((SE_meas ..).union (SE_meas ..)).union (SE_meas ..)

lemma entails_SP {f : Path} {s : Stack} (hf : follows f s)
    (hz : f 0 = 0) (hs : ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1)
    {x t h : ℕ} (hh : 0 < h) (ht : f t = (x:ℤ)) (H : two f (t+1) x h) :
    s ∈ SP x h := by
  let k := leftK s x h
  have hk : k < h := by
    have h := leftK_le s x h
    change k ≤ _ at h
    omega
  apply mem_iUnion₂.mpr
  refine ⟨k,mem_range.mpr hk,?_⟩
  obtain H1|H2|H3 := peak_split hf hz hs ht H
  · exact Or.inl (Or.inl ⟨rfl,H1⟩)
  · exact Or.inl (Or.inr ⟨rfl,H2⟩)
  · exact Or.inr ⟨rfl,H3⟩

end ER
