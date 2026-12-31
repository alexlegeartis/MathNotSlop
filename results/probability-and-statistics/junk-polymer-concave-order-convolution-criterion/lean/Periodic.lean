import Env
import Mathlib.MeasureTheory.Measure.AEMeasurable
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

def periodicRow {N : ℕ} [NeZero N] (n : ℕ) (f : ZMod N→ℝ) (u : ZMod N) : Env (n+1) :=
  firstOnly n (fun i => Real.toNNReal (f ((i:ZMod N)+u)))

def periodicMeasure {N : ℕ} [NeZero N] (n : ℕ) (f : ZMod N→ℝ) : Measure (Env (n+1)) :=
  ∑ u : ZMod N, ((N:ℝ≥0∞)⁻¹) • Measure.dirac (periodicRow n f u)

theorem periodic_probability {N : ℕ} [NeZero N] (n : ℕ) (f : ZMod N→ℝ) :
    IsProbabilityMeasure (periodicMeasure n f) := by
  rw [isProbabilityMeasure_iff]
  unfold periodicMeasure
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  rw [mul_comm,ENNReal.inv_mul_cancel (by simp [NeZero.ne N]) (by simp)]

theorem periodic_shift {N : ℕ} [NeZero N] (n : ℕ) (f : ZMod N→ℝ) (u : ZMod N)
    (h : Increments (n+1)) :
    envShift h (periodicRow n f u)=periodicRow n f (u+(h 0:ZMod N)) := by
  funext s i
  refine Fin.cases ?_ (fun j => ?_) s
  · simp [envShift,periodicRow,firstOnly,Int.cast_add,add_assoc,add_comm,add_left_comm]
  · simp [envShift,periodicRow,firstOnly]

theorem periodic_admissible {N : ℕ} [NeZero N] (n : ℕ) (f : ZMod N→ℝ) :
    Admissible (periodicMeasure n f) := by
  constructor
  · intro h
    unfold periodicMeasure
    rw [Measure.map_finset_sum' (shift_measurable h).aemeasurable]
    simp_rw [Measure.map_smul,Measure.map_dirac' (shift_measurable h),periodic_shift]
    exact Fintype.sum_equiv (Equiv.addRight (h 0:ZMod N)) _ _ (fun u => rfl)
  · unfold periodicMeasure
    rw [lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure,lintegral_dirac' _ (zeroEnergy_measurable _),smul_eq_mul]
    exact ENNReal.sum_lt_top.mpr (fun u _ => ENNReal.mul_lt_top (by simp [Nat.pos_of_ne_zero (NeZero.ne N)]) (by simp [periodicRow,firstOnly,Fin.prod_univ_succ]))

theorem periodic_positive {N : ℕ} [NeZero N] (n : ℕ) (f : ZMod N→ℝ) (hf : ∀ j,0<f j) :
    ∀ u s i, 0<(periodicRow n f u s i : ℝ) := by
  intro u s i
  refine Fin.cases ?_ (fun j => ?_) s
  · simp [periodicRow,firstOnly,Real.toNNReal_of_nonneg (hf _).le,hf]
  · simp [periodicRow,firstOnly]

theorem periodic_bounded {N : ℕ} [NeZero N] (n : ℕ) (f : ZMod N→ℝ) :
    ∃ C : ℝ, ∀ u s i, (periodicRow n f u s i:ℝ)≤C := by
  let C := 1+∑ j, |f j|
  have H (j : ZMod N) : |f j|≤∑ j,|f j| := single_le_sum (f:=fun i => |f i|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have hsum : 0≤∑ j,|f j| := sum_nonneg (fun j _ => abs_nonneg (f j))
  have hCf (j : ZMod N) : f j≤C := by
    change f j≤1+∑ j,|f j|
    linarith [le_abs_self (f j),H j]
  have hC1 : (1:ℝ)≤C := by
    change (1:ℝ)≤1+∑ j,|f j|
    linarith
  refine ⟨C,?_⟩
  intro u s i
  refine Fin.cases ?_ (fun j => ?_) s
  · change (Real.toNNReal (f ((i:ZMod N)+u)):ℝ)≤C
    rw [Real.coe_toNNReal']
    exact max_le (hCf _) ((by norm_num : (0:ℝ)≤1).trans hC1)
  · exact hC1

theorem periodic_partition {N : ℕ} [NeZero N] (n : ℕ) (p : Law ℤ) (f : ZMod N→ℝ)
    (hf : ∀ j,0<f j) (u : ZMod N) :
    partition p (periodicRow n f u)=ENNReal.ofReal (part (residue N p) f u) := by
  rw [periodicRow,partition_firstOnly]
  have hC (j : ZMod N) : |f j| ≤ ∑ j,|f j| :=
    single_le_sum (f:=fun j => |f j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have hnon (i : ℤ) : 0≤p i*f ((i:ZMod N)+u) := mul_nonneg (p.nonneg i) (hf _).le
  have hs : Summable (fun i : ℤ => p i*f ((i:ZMod N)+u)) := by
    refine (p.summable.mul_right (∑ j,|f j|)).of_nonneg_of_le hnon (fun i => ?_)
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _)) (p.nonneg i)
  have H := push_weighted (fun i : ℤ => (i:ZMod N)) p (fun j => f (j+u))
  change (∑' i : ℤ, ENNReal.ofReal (p i)*↑(Real.toNNReal (f ((i:ZMod N)+u)))) =
    ENNReal.ofReal (∑ j, residue N p j*f (j+u))
  change (∑' i : ℤ, p i*f ((i:ZMod N)+u))=∑ j, residue N p j*f (j+u) at H
  rw [← H,ENNReal.ofReal_tsum_of_nonneg hnon hs]
  apply tsum_congr
  intro i
  rw [ENNReal.ofReal_mul (p.nonneg i)]
  rfl

theorem periodic_part_nonneg {N : ℕ} [NeZero N] (p : Law ℤ) (f : ZMod N→ℝ)
    (hf : ∀ j,0<f j) (u : ZMod N) :
    0≤part (residue N p) f u := sum_nonneg (fun j _ => mul_nonneg ((residue N p).nonneg j) (hf _).le)

theorem periodic_loss_integral {N : ℕ} [NeZero N] (n : ℕ) (p : Law ℤ)
    (f : ZMod N→ℝ) (hf : ∀ j,0<f j) (B : ℝ) :
    (∫⁻ W, loss p B W ∂periodicMeasure n f)=
      ((N:ℝ≥0∞)⁻¹)*ENNReal.ofReal (∑ u, sl B (part (residue N p) f u)) := by
  unfold periodicMeasure
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure,lintegral_dirac' _ (loss_measurable p B),smul_eq_mul]
  simp_rw [loss,periodic_partition n p f hf,ENNReal.toReal_ofReal (periodic_part_nonneg p f hf _)]
  rw [← Finset.mul_sum]
  congr 1
  exact (ENNReal.ofReal_sum_of_nonneg (f:=fun u => sl B (part (residue N p) f u)) (fun _ _ => le_max_right _ _)).symm

/-- Tested over the actual positive admissible environment laws, the periodic
    comparisons force exactly all finite-group stop-loss inequalities. -/
theorem universal_implies_periodic {N : ℕ} [NeZero N] (n : ℕ) (p q : Law ℤ)
    (h : Universal (n+1) p q) :
    FinTest (residue N p) (residue N q) := by
  intro f hf B
  have H := h (periodicMeasure n f) (periodic_probability n f) (periodic_admissible n f) B
  rw [periodic_loss_integral n p f hf B,periodic_loss_integral n q f hf B] at H
  have hn : (N:ℝ≥0∞)≠0 := by simp [NeZero.ne N]
  have ht : (N:ℝ≥0∞)≠⊤ := by simp
  have H' := mul_le_mul_of_nonneg_left H (show 0≤(N:ℝ≥0∞) from bot_le)
  simp only [← mul_assoc,ENNReal.mul_inv_cancel hn ht,one_mul] at H'
  exact (ENNReal.ofReal_le_ofReal_iff (sum_nonneg (fun _ _ => le_max_right _ _))).mp H'

end
end Junk

