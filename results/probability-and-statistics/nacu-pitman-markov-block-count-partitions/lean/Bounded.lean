import NextEvent
open scoped ENNReal
open MeasureTheory
namespace EPPF
noncomputable section
open scoped Classical

def ProbabilityMarkov {R : PaintLaw} {P : Law} (S : SampleLaw R P) : Prop :=
  ∃ q : ℕ→ℕ→ℝ, (∀ n k, 0≤q n k ∧ q n k≤1) ∧ ∀ n k (h : Fin n→Prop),
    (S.ν (HistEvent (n+1) (k+1) (nextHistory h))).toReal =
      q n k * (S.ν (HistEvent n k h)).toReal

theorem actual_probability_markov {R : PaintLaw} {P : Law} (S : SampleLaw R P) :
    ActualMarkov S ↔ ProbabilityMarkov S := by
  constructor
  · rintro ⟨q,hq⟩
    letI : IsProbabilityMeasure S.ν := S.prob
    let good := fun n k => ∃ h : Fin n→Prop, 0<(S.ν (HistEvent n k h)).toReal
    let q' := fun n k => if good n k then q n k else 0
    refine ⟨q',?_,?_⟩
    · intro n k
      unfold q'
      split_ifs with H
      · obtain ⟨h,hpos⟩ := H
        have E := hq n k h
        have J : (S.ν (HistEvent (n+1) (k+1) (nextHistory h))).toReal ≤
            (S.ν (HistEvent n k h)).toReal := by
          apply ENNReal.toReal_mono (measure_ne_top _ _)
          rw [next_event]
          exact measure_mono Set.inter_subset_left
        have K := ENNReal.toReal_nonneg (a := S.ν (HistEvent (n+1) (k+1) (nextHistory h)))
        rw [E] at K J
        refine ⟨nonneg_of_mul_nonneg_left K hpos,?_⟩
        by_contra! hgt
        have E := mul_lt_mul_of_pos_right hgt hpos
        rw [one_mul] at E
        exact (not_lt_of_ge J) E
      · simp
    · intro n k h
      unfold q'
      split_ifs with H
      · exact hq n k h
      · have E : (S.ν (HistEvent n k h)).toReal=0 := by
          by_contra Z
          exact H ⟨h,lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm Z)⟩
        rw [hq n k h,E,mul_zero,mul_zero]
  · rintro ⟨q,h,hq⟩
    exact ⟨q,hq⟩
end
end EPPF
