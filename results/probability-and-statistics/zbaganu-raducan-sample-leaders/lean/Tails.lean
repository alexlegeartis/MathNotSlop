import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic
open Set Filter MeasureTheory Topology
namespace ZR
def TopAtom (μ : Measure ℝ) : Prop := ∃ x : ℝ, (∀ᵐ y ∂μ, y≤x) ∧ 0<μ.real {x}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
private lemma tails_seq (u : ℕ → ℝ) (hu : Monotone u) (hz : ∀ᵐ y ∂μ, ∃ i, y ≤ u i) :
    Tendsto (fun j => μ.real (Ioi (u j))) atTop (𝓝 0) := by
  have hm : Antitone (fun i => Ioi (u i)) := fun _ _ h => Ioi_subset_Ioi (hu h)
  have hn : μ (⋂ i, Ioi (u i)) = 0 := by
    suffices hh : ∀ᵐ y ∂μ, y ∉ ⋂ i, Ioi (u i) by
      have E := ae_iff.mp hh
      rw [show {y : ℝ | ¬y ∉ ⋂ i,Ioi (u i)}=⋂ i,Ioi (u i) by ext y; simp only [Set.mem_setOf_eq,not_not]] at E
      exact E
    filter_upwards [hz] with y hy
    obtain ⟨i,hi⟩ := hy
    exact fun h => (not_lt.mpr hi) (mem_iInter.mp h i)
  have ht := tendsto_measure_iInter_atTop (μ:=μ) (fun i => measurableSet_Ioi.nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [hn] at ht
  simpa [Measure.real,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
lemma tail_law (h : ¬ TopAtom μ) :
    (∀ᵐ y ∂μ, μ.real (Iic y)<1) ∧
    ∃ t : ℕ→ℝ, (∀ j,0<μ.real (Ioi (t j))) ∧ Tendsto (fun j=>μ.real (Ioi (t j))) atTop (𝓝 0) := by
  let U := {x : ℝ | ∀ᵐ y ∂μ, y ≤ x}
  have pos (x : ℝ) (hx : x ∉ U) : 0 < μ.real (Ioi x) := by
    refine lt_of_le_of_ne measureReal_nonneg ?_
    intro he
    apply hx
    change ∀ᵐ y ∂μ,y≤x
    rw [ae_iff]
    simpa [Ioi] using (measureReal_eq_zero_iff (μ:=μ) (s:=Ioi x)).mp he.symm
  have sm (x : ℝ) (hx : x ∉ U) : μ.real (Iic x)<1 := by
    have hp := pos x hx
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic] at hp
    linarith
  by_cases ne : U.Nonempty
  · have bd : BddBelow U := by
      by_contra hb
      have e : ∀ n : ℕ, ∃ x ∈ U, x < -(n:ℝ) := fun n => not_bddBelow_iff.mp hb _
      choose u hu hn using e
      obtain ⟨y,hy⟩ := (ae_all_iff.mpr (show ∀ n, ∀ᵐ y ∂μ, y ≤ u n from hu)).exists
      obtain ⟨n,hn'⟩ := exists_nat_gt (-y)
      linarith [hy n,hn n]
    obtain ⟨v,_,vt,hv⟩ := exists_seq_tendsto_sInf ne bd
    have ub : ∀ᵐ y ∂μ, y ≤ sInf U := by
      filter_upwards [ae_all_iff.mpr (show ∀ n, ∀ᵐ y ∂μ, y ≤ v n from hv)] with y hy
      exact ge_of_tendsto vt (Eventually.of_forall hy)
    have hz : μ.real {sInf U} = 0 := le_antisymm (not_lt.mp (fun hp => h ⟨_,ub,hp⟩)) measureReal_nonneg
    have neq : ∀ᵐ y ∂μ, y ≠ sInf U := by
      rw [ae_iff]; simpa using (measureReal_eq_zero_iff (μ:=μ) (s:={sInf U})).mp hz
    have lt : ∀ᵐ y ∂μ, y < sInf U := by
      filter_upwards [ub,neq] with y hy hn
      exact lt_of_le_of_ne hy hn
    have off (y : ℝ) (hy : y < sInf U) : y ∉ U := fun h' => (not_le.mpr hy) (csInf_le bd h')
    obtain ⟨t,tm,tl,tt⟩ := exists_seq_strictMono_tendsto (sInf U)
    refine ⟨lt.mono (fun y hy => sm y (off y hy)),t,fun j => pos _ (off _ (tl j)),tails_seq t tm.monotone ?_⟩
    filter_upwards [lt] with y hy
    obtain ⟨i,hi⟩ := (tt.eventually (lt_mem_nhds hy)).exists
    exact ⟨i,hi.le⟩
  · exact ⟨Eventually.of_forall (fun y => sm y fun h' => ne ⟨_,h'⟩),
      (fun n => (n:ℝ)),fun n => pos _ fun h' => ne ⟨_,h'⟩,
      tails_seq _ (fun _ _ h' => Nat.cast_le.mpr h') (Eventually.of_forall fun y => exists_nat_ge y)⟩
end ZR
