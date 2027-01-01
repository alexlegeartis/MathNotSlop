import SourceScope

namespace CyclicParity

universe u

/-- The equality of positive and negative counts for the odd total case,
    with the even first input represented by its distinguished head and odd tail. -/
theorem anchor_odd_counts (a : ℕ) (xs v : List ℕ)
    (hx : xs.length%2=1) (hy : v.length%2=1) (h : CrossDistinct xs v) :
    let L := (anchor a xs v).map cycSign
    L.count 1 = L.count (-1) ∧ 2*L.count 1=L.length := by
  dsimp only
  have p := anchor_odd_profile a xs v hx hy h
  have q := two_value_counts _ p.2
  omega

/-- The full mathematical conclusion of the published note, in the actual
    positive-label source formulation: the counterexample is a cyclic statistic,
    genuinely shuffle-compatible, has counterexamples to descent dependence at all
    odd lengths n≥5, and every compatible statistic has descent dependence at n≤4. -/
theorem liang_sagan_zhuang_cyclic_parity :
    (SourceCyclicStatistic cycSign ∧ SourceCompatible cycSign ∧ ¬ SourceDescentStatistic cycSign) ∧
    (∀ n : ℕ, 5≤n → n%2=1 →
      ∃ u v, Valid u ∧ Valid v ∧ u.length=n ∧ v.length=n ∧
        (descProfile u).Perm (descProfile v) ∧ cycSign u≠cycSign v) ∧
    (∀ (α : Type u) (s : List ℕ→α), SourceCyclicStatistic s → SourceCompatible s →
      ∀ u v, Valid u → Valid v → u.length=v.length → u.length≤4 →
        (descProfile u).Perm (descProfile v) → s u=s v) :=
  ⟨⟨source_sign_statistic,source_sign_compatible,source_sign_not_descent⟩,
    source_witnesses_every_odd_length,
    fun α s H K u v hu hv he hn hd => source_minimal_length_five s H K hu hv he hn hd⟩

end CyclicParity

#print axioms CyclicParity.liang_sagan_zhuang_cyclic_parity
#print axioms CyclicParity.source_question_6_4_negative
#print axioms CyclicParity.source_sign_statistic
#print axioms CyclicParity.source_sign_compatible
#print axioms CyclicParity.source_sign_not_descent
#print axioms CyclicParity.source_witnesses_every_odd_length
#print axioms CyclicParity.source_minimal_length_five
#print axioms CyclicParity.sourceShuffle_equiv
#print axioms CyclicParity.source_outputs_sound
#print axioms CyclicParity.source_outputs_complete
#print axioms CyclicParity.source_outputs_unique
#print axioms CyclicParity.source_outputs_valid
#print axioms CyclicParity.outputs_nodup
#print axioms CyclicParity.anchor_count
#print axioms CyclicParity.anchor_even_profile
#print axioms CyclicParity.anchor_odd_counts
#print axioms CyclicParity.signSum_odd_odd
#print axioms CyclicParity.descent_profile_equiv
#print axioms CyclicParity.descProfile_eq
#print axioms CyclicParity.ranked_perm
#print axioms CyclicParity.ranked_map_order
#print axioms CyclicParity.small_reps_complete
#print axioms CyclicParity.small_desc_classes
#print axioms CyclicParity.compatible_length4_pairs
