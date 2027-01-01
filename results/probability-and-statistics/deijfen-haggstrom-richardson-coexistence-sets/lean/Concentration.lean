module
public import Probability
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.ENNReal.BigOperators
@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory Set Finset Filter
namespace DH
namespace ClockLaw
variable {B : ℕ→Band} {lam : ℝ} {seed : Vertex (lengths B (scales B))→Option Bool}
noncomputable abbrev BL (B : ℕ→Band) := lengths B (scales B)
noncomputable abbrev graphB (B : ℕ→Band) := graphData (BL B) (lengths_ge (scales_cond B))
variable (C : ClockLaw (graphB B) lam seed)

noncomputable def sumSegment (ω : C.Ω) (s : Segment) : ℝ :=
  ∑ j : Fin (BL B s),C.mark ω ⟨s,j⟩
noncomputable def sumOld (ω : C.Ω) (n : ℕ) : ℝ :=
  ∑ s∈oldSegments n,C.sumSegment ω s
noncomputable def badOld (n : ℕ) : Set C.Ω :=
  {ω | (scales B n)^4/(2*((n:ℝ)+1))<C.sumOld ω n}
noncomputable def badNew (s : Segment) : Set C.Ω :=
  {ω | (scales B s.stage)^6 < |C.sumSegment ω s-(BL B s:ℝ)|}
noncomputable def bad (n : ℕ) : Set C.Ω :=
  C.badOld n ∪ ⋃ s∈newSegments n,C.badNew s

theorem raw_eq {ω : C.Ω} (R : ClockRun (graphB B) lam seed (C.mark ω)) (s : Segment) :
    (clockToRun R).raw s=C.sumSegment ω s := by
  unfold Run.raw Run.prefixWeight sumSegment
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Run.wAt,j.isLt,clockToRun]

theorem good_of_not_bad {ω : C.Ω} (R : ClockRun (graphB B) lam seed (C.mark ω))
    {n : ℕ} (h : ω∉C.bad n) : (clockToRun R).Good n := by
  have hh : ω∉C.badOld n ∧ ω∉⋃ s∈newSegments n,C.badNew s := by simpa [bad] using h
  constructor
  · have hh' : C.sumOld ω n≤(scales B n)^4/(2*((n:ℝ)+1)) := by simpa [badOld] using hh.1
    unfold Run.oldRaw
    simp_rw [C.raw_eq R]
    exact hh'
  · intro s hs
    have hn : ω∉C.badNew s := by
      intro he
      exact hh.2 (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨(newSegments_mem _ _).mpr hs,he⟩⟩)
    rw [C.raw_eq R]
    have hn' : |C.sumSegment ω s-(BL B s:ℝ)|≤(scales B s.stage)^6 := by simpa [badNew] using hn
    rwa [hs] at hn'

theorem bad_new_bound (s : Segment) :
    C.μ (C.badNew s)≤ENNReal.ofReal ((BL B s:ℝ)/(scales B s.stage)^12) := by
  have hx : 4≤scales B s.stage := scale_ge (scales_cond B) _
  have hinj : Function.Injective (fun j : Fin (BL B s)=>(⟨s,j⟩ : (graphB B).E)) := by
    intro i j h
    simpa using h
  have hh := C.chebyshev (Fin (BL B s)) (fun j=>⟨s,j⟩) hinj ((scales B s.stage)^6) (by positivity)
  rw [show (scales B s.stage)^12=((scales B s.stage)^6)^2 by ring]
  simpa [badNew,sumSegment,Fintype.card_fin] using hh

theorem bad_old_bound (n : ℕ) :
    C.μ (C.badOld n)≤ENNReal.ofReal (ε n/2) := by
  classical
  let I := Σ s : (oldSegments n), Fin (BL B s.val)
  have hc : Fintype.card I=oldCount B (scales B) n := by
    unfold I oldCount
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_attach _ _
  have hs (ω : C.Ω) : (∑ i:I,C.mark ω ⟨i.1.val,i.2⟩)=C.sumOld ω n := by
    unfold I sumOld
    rw [Fintype.sum_sigma]
    change (∑ s : oldSegments n,C.sumSegment ω s.val)=_
    exact Finset.sum_attach (oldSegments n) (C.sumSegment ω)
  have hx := scale_ge (scales_cond B) n
  let z := (scales B n)^4/(2*((n:ℝ)+1))
  have hz : 0<z := by dsimp [z]; positivity
  have hh := C.markov I (fun i=>⟨i.1.val,i.2⟩) z hz
  simp_rw [hs,hc] at hh
  exact hh.trans (ENNReal.ofReal_le_ofReal (scales_old B n))

theorem bad_bound (n : ℕ) : C.μ (C.bad n)≤ENNReal.ofReal (ε n) := by
  classical
  have hh := measure_union_le (μ:=C.μ) (C.badOld n) (⋃ s∈newSegments n,C.badNew s)
  have hnew := measure_biUnion_finset_le (μ:=C.μ) (newSegments n) C.badNew
  have hsum : ∑ s∈newSegments n,C.μ (C.badNew s)≤ENNReal.ofReal (ε n/2) := by
    calc
      _ ≤ ∑ s∈newSegments n,ENNReal.ofReal ((BL B s:ℝ)/(scales B s.stage)^12) :=
        Finset.sum_le_sum fun s _=>C.bad_new_bound s
      _ = ∑ s∈newSegments n,ENNReal.ofReal ((BL B s:ℝ)/(scales B n)^12) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(newSegments_mem _ _).mp hs]
      _ ≤ _ := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun s _=>by positivity)]
        exact ENNReal.ofReal_le_ofReal (scales_new B n)
  apply hh.trans
  calc
    _ ≤ ENNReal.ofReal (ε n/2)+ENNReal.ofReal (ε n/2) :=
      add_le_add (C.bad_old_bound n) (hnew.trans hsum)
    _ = _ := by
      rw [←ENNReal.ofReal_add (by have := ε_pos n; positivity) (by have := ε_pos n; positivity)]
      ring_nf

theorem epsilon_sum : ∑' n,ENNReal.ofReal (ε n)= (1:ℝ≥0∞)/4 := by
  have h : ENNReal.ofReal (1/2:ℝ)=(2:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have he (n : ℕ) : ENNReal.ofReal (ε n)=((2:ℝ≥0∞)⁻¹)^(n+3) := by
    rw [ε,ENNReal.ofReal_pow (by norm_num),h]
  simp_rw [he,pow_add,ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp [ENNReal.toReal_mul,ENNReal.toReal_pow] <;> norm_num

theorem bad_sum : ∑' n,C.μ (C.bad n)≤(1:ℝ≥0∞)/4 :=
  (ENNReal.tsum_le_tsum C.bad_bound).trans_eq epsilon_sum

theorem ae_good_tail : ∀ᵐ ω ∂C.μ,∃ N,∀ n≥N,ω∉C.bad n := by
  have hh := ae_eventually_notMem (μ:=C.μ) (s:=C.bad)
    (ne_top_of_le_ne_top (by norm_num : (1:ℝ≥0∞)/4≠∞) C.bad_sum)
  exact hh.mono fun ω h=>Filter.eventually_atTop.mp h

theorem good_all_positive : 0<C.μ {ω | ∀ n,ω∉C.bad n} := by
  have hbad : C.μ (⋃ n,C.bad n)≤(1:ℝ≥0∞)/4 := (measure_iUnion_le _).trans C.bad_sum
  have hcover : ((⋃ n,C.bad n)∪{ω | ∀ n,ω∉C.bad n})=univ := by ext ω; simp; tauto
  have hb := measure_union_le (μ:=C.μ) (⋃ n,C.bad n) {ω | ∀ n,ω∉C.bad n}
  rw [hcover,C.probability] at hb
  by_contra! h
  have hzero := nonpos_iff_eq_zero.mp h
  rw [hzero,add_zero] at hb
  exact (not_le_of_gt (by norm_num : (1:ℝ≥0∞)/4<1)) (hb.trans hbad)

end ClockLaw
#print axioms DH.ClockLaw.bad_bound
#print axioms DH.ClockLaw.ae_good_tail
#print axioms DH.ClockLaw.good_all_positive
end DH
