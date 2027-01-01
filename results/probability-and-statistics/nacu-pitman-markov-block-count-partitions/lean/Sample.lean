import Paintbox
import PathCount
import Cylinder
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Algebra.Order.Archimedean.Real.Basic
open scoped ENNReal
open MeasureTheory Filter Topology
namespace EPPF

instance labelMeasurable : MeasurableSpace (Option ℕ) := ⊤

abbrev Path := ℕ → Option ℕ
abbrev Joint := Mass × Path

def labelMass (s : Mass) : Option ℕ → ℝ≥0∞
  | none => s.2
  | some a => s.1 a

def Matches {n k : ℕ} (f : Fin n→Fin k) (s : Path) : Prop :=
  ∀ i j : Fin n, f i=f j ↔ i=j ∨ ∃ a : ℕ, s i=some a ∧ s j=some a

def Typical (x : Joint) : Prop :=
  (∀ j, 0<x.1.1 j → ∃ i, x.2 i=some j) ∧
  (∀ i j, x.2 i=some j → 0<x.1.1 j) ∧
  (x.1.2=0 → ∀ i, x.2 i ≠ none) ∧
  Tendsto (fun n => ((dustSeen x.2 n).card : ℝ)/n) atTop (𝓝 x.1.2.toReal)

-- Joint conditional paintbox sampling on the countable label alphabet.
-- Conditional on the mass state, labels are iid with indicated probabilities.
-- The conditional finite cylinders give the iid law; frequency is the ordinary
-- iid strong law for a label indicator and no_zero a countable union of nulls.
-- The four Typical properties are derived below.
structure SampleLaw (R : PaintLaw) (P : Law) where
  ν : Measure Joint
  prob : IsProbabilityMeasure ν
  marginal : Measure.map Prod.fst ν = R.μ
  cylinder : ∀ n k (f : Fin n→Fin k), canonical f →
    ν {x | Matches f x.2} = ENNReal.ofReal (P.p (sizes f))
  conditional_cylinders : ∀ (A : Set Mass), MeasurableSet A → ∀ n (f : Fin n→Option ℕ),
    ν {x | x.1∈A ∧ ∀ i : Fin n, x.2 i=f i} =
      ∫⁻ s in A, ∏ i : Fin n, labelMass s (f i) ∂R.μ
  frequency : ∀ a : Option ℕ, ∀ᵐ x ∂ν,
    Tendsto (fun n => (((Finset.range n).filter fun i=>x.2 i=a).card:ℝ)/n)
      atTop (𝓝 (labelMass x.1 a).toReal)
  no_zero : ∀ᵐ x ∂ν, ∀ i, labelMass x.1 (x.2 i) ≠ 0

-- Pitman Thm 2.2, conditional sampling, and iid strong law.
def SamplingInput : Prop :=
  ∀ (R : PaintLaw) (P : Law), Represents R P → Nonempty (SampleLaw R P)

def Diverges {R : PaintLaw} {P : Law} (S : SampleLaw R P) : Prop :=
  ∀ᵐ x ∂S.ν, Tendsto (blocksSeen x.2) atTop atTop

theorem dust_ne_top (x : Mass) (hx : ProperMass x) : x.2 ≠ ∞ := by
  intro h
  have E := hx.2
  rw [h,top_add] at E
  exact ENNReal.top_ne_one E

theorem dust_many {s : Path} {p : ℝ} (hp : 0<p)
    (H : Tendsto (fun n => ((dustSeen s n).card : ℝ)/n) atTop (𝓝 p)) :
    Tendsto (fun n => (dustSeen s n).card) atTop atTop := by
  rw [tendsto_atTop]
  intro k
  obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ)/(p/2))
  have J := H.eventually (Ioi_mem_nhds (show p/2 < p by linarith))
  filter_upwards [J,eventually_ge_atTop (max N 1)] with n hn hge
  have hn' : 0<(n:ℝ) := by
    exact_mod_cast (show 0<n from by omega)
  have hNn : (k:ℝ)/(p/2) < (n:ℝ) := hN.trans_le (by exact_mod_cast le_trans (le_max_left N 1) hge)
  have G := (div_lt_iff₀ (show 0<p/2 by linarith)).mp hNn
  have E := (lt_div_iff₀ hn').mp hn
  exact_mod_cast (show (k:ℝ) ≤ ((dustSeen s n).card:ℝ) by nlinarith)

theorem sample_proper {R : PaintLaw} {P : Law} (S : SampleLaw R P) :
    ∀ᵐ x ∂S.ν, ProperMass x.1 := by
  apply ae_of_ae_map measurable_fst.aemeasurable
  rw [S.marginal]
  exact R.proper

theorem atom_ne_top (x : Mass) (hx : ProperMass x) (j : ℕ) : x.1 j ≠ ∞ := by
  have H : x.1 j ≤ 1 := calc
    _ ≤ ∑' i, x.1 i := ENNReal.le_tsum j
    _ ≤ x.2 + ∑' i, x.1 i := le_add_self
    _ = 1 := hx.2
  exact ne_of_lt (H.trans_lt ENNReal.one_lt_top)

theorem atom_hit_of_rate (s : Path) (j : ℕ) {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun n => (((Finset.range n).filter fun i => s i=some j).card:ℝ)/n)
      atTop (𝓝 p)) : ∃ i, s i=some j := by
  by_contra! hn
  have z : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 p) := by simpa [hn] using h
  exact hp.ne (tendsto_nhds_unique tendsto_const_nhds z)

theorem SampleLaw.typical {R : PaintLaw} {P : Law} (S : SampleLaw R P) :
    ∀ᵐ x ∂S.ν, Typical x := by
  have H := ae_all_iff.mpr S.frequency
  filter_upwards [sample_proper S,H,S.no_zero] with x hp hf hn
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    exact atom_hit_of_rate x.2 j (ENNReal.toReal_pos hj.ne' (atom_ne_top x.1 hp j)) (hf (some j))
  · intro i j he
    have H := hn i
    rw [he] at H
    exact pos_iff_ne_zero.mpr H
  · intro hd i he
    have H := hn i
    rw [he] at H
    exact H hd
  · exact hf none

theorem cap_measurable (k : ℕ) : MeasurableSet {s : Mass | capacity s.1 k} := by
  have E : {s : Mass | capacity s.1 k} =
      ⋂ i : Fin k, {s : Mass | 0<s.1 i} := by
    ext s
    simp only [Set.mem_setOf_eq,Set.mem_iInter,capacity]
    exact ⟨fun h i=>h i i.isLt,fun h i hi=>h ⟨i,hi⟩⟩
  rw [E]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    ((measurable_pi_apply i.val).comp measurable_fst)

theorem infinite_measurable :
    MeasurableSet {s : Mass | 0<s.2 ∨ ∀ k, capacity s.1 k} := by
  have E : {s : Mass | 0<s.2 ∨ ∀ k, capacity s.1 k} =
    {s : Mass | 0<s.2} ∪ ⋂ k : ℕ, {s : Mass | capacity s.1 k} := by ext s; simp
  rw [E]
  exact (measurableSet_lt measurable_const measurable_snd).union
    (MeasurableSet.iInter cap_measurable)

theorem diverges_iff {R : PaintLaw} {P : Law} (S : SampleLaw R P) :
    Diverges S ↔ InfiniteBlocks R := by
  have H : ∀ᵐ x ∂S.ν, (Tendsto (blocksSeen x.2) atTop atTop ↔
      0<x.1.2 ∨ ∀ k, capacity x.1.1 k) := by
    filter_upwards [sample_proper S,S.typical] with x hp ht
    exact growth x.2 x.1.1 x.1.2 hp.1 ht.1 ht.2.1 ht.2.2.1
      (fun hd=>dust_many (ENNReal.toReal_pos hd.ne' (dust_ne_top x.1 hp)) ht.2.2.2)
  have J : InfiniteBlocks R ↔ ∀ᵐ x ∂S.ν, 0<x.1.2 ∨ ∀ k, capacity x.1.1 k := by
    unfold InfiniteBlocks
    rw [← S.marginal]
    exact ae_map_iff measurable_fst.aemeasurable infinite_measurable
  rw [J]
  exact ⟨fun D => (D.and H).mono fun _ h=>h.2.mp h.1,
    fun D => (D.and H).mono fun _ h=>h.2.mpr h.1⟩

theorem actual_count_on_cylinder {R : PaintLaw} {P : Law} (S : SampleLaw R P)
    {n k : ℕ} {f : Fin n→Fin k} (h : canonical f) :
    ∀ x : Joint, Matches f x.2 → blocksSeen x.2 n = k := by
  intro x hx
  exact cylinder_blocks x.2 h hx

theorem one_rate {R : PaintLaw} {P : Law} (S : SampleLaw R P) (ho : OneAtom R) :
    ∀ᵐ x ∂S.ν, Tendsto (fun n => (blocksSeen x.2 n : ℝ)/n)
      atTop (𝓝 x.1.2.toReal) := by
  have H : ∀ᵐ x ∂S.ν, ¬capacity x.1.1 2 := by
    apply ae_of_ae_map (p := fun s : Mass => ¬capacity s.1 2) measurable_fst.aemeasurable
    rw [S.marginal]
    exact ho
  filter_upwards [H,S.typical,sample_proper S] with x hbad ht hp
  apply dust_rate x.2 (fun i j he=>?_ ) ht.2.2.2
  by_contra hn
  apply hbad
  intro a ha
  have hj : 1≤j := by omega
  exact (ht.2.1 i j he).trans_le (hp.1 (show a≤j by omega))
end EPPF
