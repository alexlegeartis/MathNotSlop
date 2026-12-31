import Pattern

namespace DY
open Finset Function
noncomputable section

def posSet {N k} (i:Fin k→Label N) : Finset (Label N) := univ.image i

theorem posSet_card {N k} {i:Fin k→Label N} (hi:StrictMono i) :
    (posSet i).card=k := by simp [posSet,card_image_of_injective _ hi.injective]

theorem posSet_enum {N k} {i:Fin k→Label N} (hi:StrictMono i) :
    (posSet i).orderEmbOfFin (posSet_card hi)=i := by
  exact (Finset.orderEmbOfFin_unique _ (fun j=>mem_image_of_mem i (mem_univ j)) hi).symm

def posPerm {N} (W:Finset (Label N)) (i:Fin W.card→Label N) (hi:StrictMono i) : Perm N :=
  matchPerm W (posSet i) (posSet_card hi).symm

theorem posPerm_enum {N} (W:Finset (Label N)) (i:Fin W.card→Label N) (hi:StrictMono i)
    (j:Fin W.card) : posPerm W i hi (enum W j)=i j := by
  have hw:enum W j∈W:=enum_mem W j
  unfold posPerm
  rw [matchPerm_mem W (posSet i) (posSet_card hi).symm hw]
  change ((matchSet W (posSet i) (posSet_card hi).symm (W.orderIsoOfFin rfl j)):posSet i).val=i j
  rw [matchSet_enum W (posSet i) (posSet_card hi).symm j]
  exact congrFun (posSet_enum hi) j

theorem posPerm_class {N} (W:Finset (Label N)) (i:Fin W.card→Label N) (hi:StrictMono i)
    (a:Label N) : posPerm W i hi a∈posSet i↔a∈W :=
  matchPerm_class W _ _ a

theorem posPerm_mono {N} (W:Finset (Label N)) (i:Fin W.card→Label N) (hi:StrictMono i)
    (a b:Label N) (ha:a∈W) (hb:b∈W) (hab:a<b) :
    posPerm W i hi a<posPerm W i hi b :=
  matchPerm_mono W _ _ ha hb hab

theorem posPerm_mono_compl {N} (W:Finset (Label N)) (i:Fin W.card→Label N) (hi:StrictMono i)
    (a b:Label N) (ha:a∉W) (hb:b∉W) (hab:a<b) :
    posPerm W i hi a<posPerm W i hi b :=
  matchPerm_mono_compl W _ _ ha hb hab

theorem posPerm_avoid {N} (W:Finset (Label N)) (i:Fin W.card→Label N) (hi:StrictMono i) :
    Avoid321 (posPerm W i hi) :=
  two_classes_avoid _ W (posPerm_mono W i hi) (posPerm_mono_compl W i hi)

theorem posPerm_canonical {N} (W:Finset (Label N)) (i:Fin W.card→Label N) (hi:StrictMono i)
    (he:∀j,i j<enum W j) : excedanceValues (posPerm W i hi)=W := by
  apply canonical_of_two_classes _ W (posPerm_mono W i hi) (posPerm_mono_compl W i hi)
  intro a ha
  obtain ⟨j,rfl⟩:=enum_surj ha
  rw [posPerm_enum]
  exact he j

/-- All complement values retain their rank within the complement. -/
theorem matchPerm_compl_rank {N} (W I:Finset (Label N)) (h:W.card=I.card) {a:Label N}
    (ha:a∉W) :
    countLE Iᶜ (matchPerm W I h a)=countLE Wᶜ a := by
  have hc:Wᶜ.card=Iᶜ.card:=by simp [card_compl,h]
  obtain ⟨j,hj⟩:=enum_surj (W:=Wᶜ) (mem_compl.mpr ha)
  have he:matchPerm W I h a=Iᶜ.orderEmbOfFin hc.symm j:=by
    rw [matchPerm_notMem W I h ha]
    have hh: (⟨a,mem_compl.mpr ha⟩:↥(Wᶜ : Finset (Label N)))= (Wᶜ : Finset (Label N)).orderIsoOfFin rfl j:=Subtype.ext hj.symm
    rw [hh]
    exact matchSet_enum Wᶜ Iᶜ hc j
  rw [he,countLE_orderEmb,←hj,countLE_enum]

/-- Number of complement positions before i_j is precisely i_j - j.
All indices are zero-based. -/
theorem complement_before {N k} {i:Fin k→Label N} (hi:StrictMono i) (j:Fin k) :
    countLT (posSet i)ᶜ (i j)=(i j).val-j.val := by
  have hc:=countLT_compl (posSet i) (i j)
  have he:countLT (posSet i) (i j)=j.val:=by
    rw [←congrFun (posSet_enum hi) j,countLT_orderEmb]
  omega

/-- Exact cross-class comparison, the crucial nontrivial constraint. -/
theorem posPerm_compare {N} (W:Finset (Label N)) (i:Fin W.card→Label N) (hi:StrictMono i)
    (j:Fin W.card) (a:Label N) (ha:a∉W) :
    posPerm W i hi a < i j ↔ countLE Wᶜ a≤(i j).val-j.val := by
  have hp:posPerm W i hi a∈(posSet i)ᶜ:=mem_compl.mpr (fun h=>
    ha ((posPerm_class W i hi a).1 h))
  have hr:=matchPerm_compl_rank W (posSet i) (posSet_card hi).symm ha
  have hcmp:=count_rank_compare (W:=(posSet i)ᶜ) (a:=posPerm W i hi a) (b:=i j) hp
  change countLE (posSet i)ᶜ (posPerm W i hi a)=countLE Wᶜ a at hr
  rw [hr,complement_before hi j] at hcmp
  exact hcmp

/-- Encoding an actual 321-avoiding permutation by the positions of
its nonminimum values and then filling the complement recovers it. -/
theorem recover_perm {N} (p:Perm N) (hA:Avoid321 p) :
    let W:=excedanceValues p
    let i:=fun j:Fin W.card=>p (enum W j)
    let hi:StrictMono i:=fun j k h=>excedance_mono p hA (enum_mem W j) ((enum W).strictMono h)
    posPerm W i hi=p := by
  dsimp only
  let W:=excedanceValues p
  let i:=fun j:Fin W.card=>p (enum W j)
  have hi:StrictMono i:=fun j k h=>excedance_mono p hA (enum_mem W j) ((enum W).strictMono h)
  change posPerm W i hi=p
  have hclass (a:Label N):p a∈posSet i↔a∈W:=by
    constructor
    · intro ha
      obtain ⟨j,_,hj⟩:=mem_image.mp ha
      have hh:enum W j=a:=p.injective hj
      rw [←hh]; exact enum_mem W j
    · intro ha
      obtain ⟨j,rfl⟩:=enum_surj ha
      exact mem_image_of_mem i (mem_univ j)
  apply Equiv.ext
  intro a
  by_cases ha:a∈W
  · obtain ⟨j,rfl⟩:=enum_surj ha
    exact posPerm_enum W i hi j
  · unfold posPerm
    rw [matchPerm_notMem W (posSet i) (posSet_card hi).symm ha]
    symm
    refine matchSet_unique Wᶜ (posSet i)ᶜ _ (fun a=>p a) ?_ ?_ ⟨a,mem_compl.mpr ha⟩
    · intro b hb
      exact mem_compl.mpr (fun hh=>mem_compl.mp hb ((hclass b).1 hh))
    · intro b c hb hc hbc
      exact complement_mono p (mem_compl.mp hc) hbc

end
end DY
