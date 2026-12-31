import RankHausdorff
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open Set Filter Function MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section

-- Actual cylinder sets of a reduced Michon tree in a compact metric Cantor
-- space. No measure-comparison assertion is part of this structure.
structure CylinderSystem (C : Type*) [MetricSpace C] where
  cyl : ℕ→Set C
  clopen : ∀ i, IsOpen (cyl i) ∧ IsClosed (cyl i)
  diameter_pos : ∀ i, 0<ediam (cyl i)
  diameter_finite : ∀ i, ediam (cyl i)<∞
  inj : Injective cyl
  nested : ∀ i j, ¬Disjoint (cyl i) (cyl j) → cyl i⊆cyl j ∨ cyl j⊆cyl i
  strict_diam : ∀ i j, cyl i⊆cyl j → i≠j → ediam (cyl i)<ediam (cyl j)
  finite_ancestors : ∀ i, {j | cyl i⊆cyl j}.Finite
  small : ∀ x ε,0<ε→∃ i,x∈cyl i ∧ ediam (cyl i)≤ε
  hull : ∀ A : Set C,0<ediam A→∃ i,A⊆cyl i ∧ ediam (cyl i)≤ediam A

def rho (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1/((n:ℝ)+1))
theorem rho_pos (n : ℕ) : 0<rho n := ENNReal.ofReal_pos.mpr (by positivity)
theorem rho_anti : Antitone rho := by
  intro i j hij
  unfold rho
  exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
theorem rho_zero : Tendsto rho atTop (𝓝 0) := by
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto (fun n : ℕ=>ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0)
  simpa [Function.comp_def] using hh

variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) (μ : Measure C) (s : ℝ)

def cost (i : ℕ) : ℝ≥0∞ := ediam (T.cyl i)^s
def density (i : ℕ) : ℝ≥0∞ := μ (T.cyl i)/cost T s i
theorem cost_pos (i : ℕ) : 0<cost T s i := ENNReal.rpow_pos (T.diameter_pos i) (T.diameter_finite i).ne
theorem cost_finite (i : ℕ) : cost T s i<∞ :=
  lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero (T.diameter_pos i).ne' (T.diameter_finite i).ne)

-- Countable cofinal sequence of radius cutoffs: precisely the limsup over
-- shrinking cylinders containing the point in the reduced tree.
def cut (n : ℕ) (x : C) : ℝ≥0∞ := by
  classical
  exact ⨆ i : ℕ, if x∈T.cyl i ∧ ediam (T.cyl i)≤rho n then density T μ s i else 0
def L (x : C) : ℝ≥0∞ := ⨅ n,cut T μ s n x

theorem cut_measurable (n : ℕ) : Measurable (cut T μ s n) := by
  classical
  unfold cut
  apply Measurable.iSup
  intro i
  have hm : MeasurableSet {x | x∈T.cyl i ∧ ediam (T.cyl i)≤rho n} := by
    by_cases h : ediam (T.cyl i)≤rho n
    · simpa [h] using (T.clopen i).1.measurableSet
    · simp [h]
  exact Measurable.ite hm measurable_const measurable_const

theorem L_measurable : Measurable (L T μ s) := by
  unfold L
  exact Measurable.iInf (cut_measurable T μ s)
theorem cut_anti (x : C) : Antitone (fun n=>cut T μ s n x) := by
  classical
  intro n m hnm
  unfold cut
  apply iSup_le
  intro i
  split_ifs with h
  · have hh : x∈T.cyl i ∧ ediam (T.cyl i)≤rho n := ⟨h.1,h.2.trans (rho_anti hnm)⟩
    have he := le_iSup (fun j=>if x∈T.cyl j ∧ ediam (T.cyl j)≤rho n then density T μ s j else 0) i
    simpa [hh] using he
  · exact bot_le

theorem ratio_le_cut {n i : ℕ} {x : C} (hx : x∈T.cyl i) (hdiam : ediam (T.cyl i)≤rho n) :
    density T μ s i≤cut T μ s n x := by
  classical
  unfold cut
  have h := le_iSup (fun j=>if x∈T.cyl j ∧ ediam (T.cyl j)≤rho n then density T μ s j else 0) i
  simpa [hx,hdiam] using h

-- A high-density point admits a cylinder at any desired small scale with
-- strictly larger density than q.
theorem high_small {x : C} {q r : ℝ≥0∞} (h : q<L T μ s x) (hr : 0<r) :
    ∃ i,x∈T.cyl i ∧ ediam (T.cyl i)≤r ∧ q<density T μ s i := by
  classical
  obtain ⟨n,hn⟩:=(rho_zero.eventually (gt_mem_nhds hr)).exists
  have hc : q<cut T μ s n x := h.trans_le (iInf_le _ n)
  unfold cut at hc
  obtain ⟨i,hi⟩:=lt_iSup_iff.mp hc
  split_ifs at hi with hi'
  · exact ⟨i,hi'.1,hi'.2.trans hn.le,hi⟩
  · exact False.elim (not_lt_of_ge bot_le hi)

theorem low_has_cut {x : C} {q : ℝ≥0∞} (h : L T μ s x<q) :
    ∃ n,cut T μ s n x≤q := by
  obtain ⟨n,hn⟩:=iInf_lt_iff.mp h
  exact ⟨n,hn.le⟩

theorem high_cost_lt {i : ℕ} {q : ℝ≥0∞} (h : q<density T μ s i) :
    q*cost T s i<μ (T.cyl i) :=
  (ENNReal.lt_div_iff_mul_lt (.inl (cost_pos T s i).ne') (.inl (cost_finite T s i).ne)).mp h

theorem low_cost_le {i : ℕ} {q : ℝ≥0∞} (h : density T μ s i≤q) :
    μ (T.cyl i)≤q*cost T s i :=
  (ENNReal.div_le_iff_le_mul (.inl (cost_pos T s i).ne') (.inl (cost_finite T s i).ne)).mp h

#print axioms high_small
#print axioms low_has_cut
#print axioms L_measurable
end
end PB
