import Small

namespace CyclicParity

/-- Literal §1.1 definition: a length-m+n distinct-letter word that contains
    rotations of the two inputs as subsequences. -/
def SourceShuffleRel (u v w : List ℕ) : Prop :=
  w.Nodup ∧ w.length=u.length+v.length ∧
    ∃ a b, u.IsRotated a ∧ v.IsRotated b ∧ a.Sublist w ∧ b.Sublist w

theorem restriction_of_sublist {a b w u : List ℕ}
    (ha : a.Sublist w) (hp : w.Perm (a++b))
    (hA : ∀ z∈a,z∈u) (hB : ∀ z∈b,z∉u) : restrict w u=a := by
  let p : ℕ→Bool := fun z => decide (z∈u)
  have hfa : a.filter p=a := List.filter_eq_self.mpr (fun z hz => by simp [p,hA z hz])
  have hfb : b.filter p=[] := List.filter_eq_nil_iff.mpr (fun z hz => by simp [p,hB z hz])
  have H := hp.filter p
  rw [List.filter_append,hfa,hfb,List.append_nil] at H
  have hsub := ha.filter p
  rw [hfa] at hsub
  exact (hsub.eq_of_length H.length_eq.symm).symm

theorem sourceShuffle_equiv {u v w : List ℕ} (hn : (u++v).Nodup) :
    SourceShuffleRel u v w ↔ ShuffleRel u v w := by
  constructor
  · rintro ⟨hw,hlen,a,b,ha,hb,has,hbs⟩
    have habP : (a++b).Perm (u++v) := ha.perm.symm.append hb.perm.symm
    have habN : (a++b).Nodup := habP.nodup_iff.mpr hn
    have habS : (a++b) ⊆ w := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact has.subset h
      · exact hbs.subset h
    have hp : (a++b).Perm w := List.Subperm.perm_of_length_le (habN.subperm habS) (by
      simp only [List.length_append]
      rw [←ha.perm.length_eq,←hb.perm.length_eq,hlen])
    have hd := List.disjoint_left.mp (List.nodup_append'.mp hn).2.2
    have h1 : restrict w u=a :=
      restriction_of_sublist has hp.symm (fun z hz => ha.mem_iff.mpr hz)
        (fun z hz H => hd H (hb.mem_iff.mpr hz))
    have h2 : restrict w v=b :=
      restriction_of_sublist hbs (hp.symm.trans List.perm_append_comm)
        (fun z hz => hb.mem_iff.mpr hz)
        (fun z hz H => hd (ha.mem_iff.mpr hz) H)
    exact ⟨hp.symm.trans habP, h1.symm ▸ ha, h2.symm ▸ hb⟩
  · intro h
    refine ⟨h.1.nodup_iff.mpr hn,?_,restrict w u,restrict w v,h.2.1,h.2.2,?_,?_⟩
    · simpa using h.1.length_eq
    · exact List.filter_sublist
    · exact List.filter_sublist

theorem shuffles_map (f : ℕ→ℕ) (u v : List ℕ) :
    shuffles (u.map f) (v.map f) = (shuffles u v).map (List.map f) := by
  induction u generalizing v with
  | nil => simp [shuffles]
  | cons a u ih =>
    induction v with
    | nil => simp [shuffles]
    | cons b v ihv =>
      have H1 := ih (b::v)
      have H2 := ihv
      simp only [List.map_cons] at H1 H2
      simp only [List.map_cons,shuffles,List.map_append,List.map_map,Function.comp_def]
      rw [H1,H2]
      simp [List.map_map,Function.comp_def]

theorem cyclicPermutations_map (f : ℕ→ℕ) (u : List ℕ) :
    (u.map f).cyclicPermutations = u.cyclicPermutations.map (List.map f) := by
  apply List.ext_getElem
  · cases u with
    | nil => rfl
    | cons a u => simp [List.length_cyclicPermutations_cons]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_cyclicPermutations,List.getElem_cyclicPermutations,
      ←List.map_rotate]

theorem anchor_map_aux (f : ℕ→ℕ) (a : ℕ) (xs : List ℕ) (L : List (List ℕ)) :
    (L.map (List.map f)).flatMap (fun r => (shuffles (xs.map f) r).map (List.cons (f a))) =
      (L.flatMap (fun r => (shuffles xs r).map (List.cons a))).map (List.map f) := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp [shuffles_map,List.map_map,Function.comp_def,ih]

theorem anchor_map (f : ℕ→ℕ) (a : ℕ) (xs v : List ℕ) :
    anchor (f a) (xs.map f) (v.map f) = (anchor a xs v).map (List.map f) := by
  unfold anchor
  rw [cyclicPermutations_map]
  exact anchor_map_aux f a xs _

theorem outputs_map (f : ℕ→ℕ) (u v : List ℕ) :
    outputs (u.map f) (v.map f) = (outputs u v).map (List.map f) := by
  cases u with
  | nil => simp [outputs]
  | cons a xs =>
    cases v with
    | nil => simp [outputs]
    | cons b ys =>
      simp only [List.map_cons,outputs,List.length_cons,List.length_map]
      by_cases H : (xs.length+1)%2=1 ∧ (ys.length+1)%2=0
      · rw [if_pos H,if_pos H]
        simpa only [List.map_cons] using anchor_map f b ys (a::xs)
      · rw [if_neg H,if_neg H]
        simpa only [List.map_cons] using anchor_map f a xs (b::ys)

end CyclicParity
