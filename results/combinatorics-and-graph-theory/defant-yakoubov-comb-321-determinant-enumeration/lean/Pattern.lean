import OrderData

namespace DY
open Finset Function
noncomputable section

/-- Value -> position permutation convention. A 321 occurrence is
three increasing values whose positions are strictly decreasing. -/
def Avoid321 {N} (p:Perm N) : Prop :=
  ∀ a b c:Label N,a<b→b<c→p c<p b→p b<p a→False

def HasLaterSmaller {N} (p:Perm N) (b:Label N) : Prop :=
  ∃a:Label N,a<b ∧ p b<p a

def excedanceValues {N} (p:Perm N) : Finset (Label N) := by
  classical
  exact univ.filter (HasLaterSmaller p)

theorem mem_excedance {N} (p:Perm N) (b:Label N) :
    b∈excedanceValues p↔HasLaterSmaller p b := by classical simp [excedanceValues]

/-- At position i < value b (zero-based), one of the b smaller
labels must occur later. -/
theorem pos_lt_hasLater {N} (p:Perm N) (b:Label N) (h:p b<b) :
    HasLaterSmaller p b := by
  by_contra hn
  have hsub:(Finset.Iio b).image p⊆Finset.Iio (p b):=by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    have hab:=mem_Iio.mp ha
    apply mem_Iio.mpr
    by_contra! hle
    have hne:p a≠p b:=fun he=>hab.ne (p.injective he)
    exact hn ⟨a,hab,lt_of_le_of_ne hle hne.symm⟩
  have hc:=card_le_card hsub
  rw [card_image_of_injective _ p.injective,Fin.card_Iio,Fin.card_Iio] at hc
  exact (not_le_of_gt h) hc

/-- A nonminimum value in a 321-avoider has no larger value before it.
The count of earlier distinct smaller labels is strictly below b. -/
theorem hasLater_pos_lt {N} (p:Perm N) (hA:Avoid321 p) (b:Label N)
    (h:HasLaterSmaller p b) : p b<b := by
  obtain ⟨a,hab,hpos⟩:=h
  have hs:(Finset.Iio (p b)).image p.symm ⊂ Finset.Iio b:=by
    apply lt_of_le_of_ne
    · intro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      apply mem_Iio.mpr
      by_contra! hle
      have hne:p.symm i≠b:=by
        intro he
        have hh:=congrArg p he
        simp at hh
        exact (mem_Iio.mp hi).ne hh
      have hg:b<p.symm i:=lt_of_le_of_ne hle hne.symm
      have hi':p (p.symm i)<p b:=by simpa using mem_Iio.mp hi
      exact hA a b (p.symm i) hab hg hi' hpos
    · intro he
      have ha:a∈Finset.Iio b:=mem_Iio.mpr hab
      rw [←he] at ha
      obtain ⟨i,hi,hia⟩:=mem_image.mp ha
      have hei:i=p a:=by rw [←hia,p.apply_symm_apply]
      exact (not_lt_of_ge hpos.le) (hei ▸ mem_Iio.mp hi)
  have hc:=card_lt_card hs
  rw [card_image_of_injective _ p.symm.injective,Fin.card_Iio,Fin.card_Iio] at hc
  exact hc

theorem excedance_iff_pos_lt {N} (p:Perm N) (hA:Avoid321 p) (b:Label N) :
    b∈excedanceValues p↔p b<b := by
  rw [mem_excedance]
  exact ⟨hasLater_pos_lt p hA b,pos_lt_hasLater p b⟩

theorem excedance_mono {N} (p:Perm N) (hA:Avoid321 p) {a b:Label N}
    (ha:a∈excedanceValues p) (hab:a<b) : p a<p b := by
  obtain ⟨d,hda,hp⟩:=(mem_excedance p a).1 ha
  by_contra! hle
  have hne:p b≠p a:=fun he=>hab.ne (p.injective he.symm)
  exact hA d a b hda hab (lt_of_le_of_ne hle hne) hp

theorem complement_mono {N} (p:Perm N) {a b:Label N}
    (hb:b∉excedanceValues p) (hab:a<b) : p a<p b := by
  by_contra! hle
  have hne:p b≠p a:=fun he=>hab.ne (p.injective he.symm)
  exact hb ((mem_excedance p b).2 ⟨a,hab,lt_of_le_of_ne hle hne⟩)

/-- A union of two increasing value classes is 321-avoiding. -/
theorem two_classes_avoid {N} (p:Perm N) (W:Finset (Label N))
    (hW:∀a b,a∈W→b∈W→a<b→p a<p b)
    (hC:∀a b,a∉W→b∉W→a<b→p a<p b) : Avoid321 p := by
  intro a b c hab hbc hcb hba
  by_cases ha:a∈W <;> by_cases hb:b∈W <;> by_cases hc:c∈W
  all_goals first
    | exact (not_lt_of_gt hba) (hW a b ha hb hab)
    | exact (not_lt_of_gt hcb) (hW b c hb hc hbc)
    | exact (not_lt_of_gt (hcb.trans hba)) (hW a c ha hc (hab.trans hbc))
    | exact (not_lt_of_gt hba) (hC a b ha hb hab)
    | exact (not_lt_of_gt hcb) (hC b c hb hc hbc)
    | exact (not_lt_of_gt (hcb.trans hba)) (hC a c ha hc (hab.trans hbc))

/-- If the values in W have strictly earlier positions than their
labels, and both classes increase, W is the canonical class. -/
theorem canonical_of_two_classes {N} (p:Perm N) (W:Finset (Label N))
    (hW:∀a b,a∈W→b∈W→a<b→p a<p b)
    (hC:∀a b,a∉W→b∉W→a<b→p a<p b)
    (he:∀a,a∈W→p a<a) : excedanceValues p=W := by
  have hA:=two_classes_avoid p W hW hC
  ext b
  constructor
  · intro hb
    by_contra hbn
    obtain ⟨a,hab,hba⟩:=(mem_excedance p b).1 hb
    by_cases ha:a∈W
    · obtain ⟨d,hda,hpa⟩:=pos_lt_hasLater p a (he a ha)
      exact hA d a b hda hab hba hpa
    · exact (not_lt_of_gt hba) (hC a b ha hbn hab)
  · intro hb
    exact (mem_excedance p b).2 (pos_lt_hasLater p b (he b hb))

end
end DY
