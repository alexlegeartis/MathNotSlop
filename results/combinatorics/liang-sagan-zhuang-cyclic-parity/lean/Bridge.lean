import Anchor

namespace CyclicParity

/-- Restriction of a word to the letters in a designated label set. -/
def restrict (w u : List ℕ) : List ℕ := w.filter (fun z => decide (z∈u))

theorem restrict_cons_mem {a : ℕ} {t u : List ℕ} (h : a∈u) :
    restrict (a::t) u = a::restrict t u := by
  unfold restrict
  rw [List.filter_cons_of_pos (by simpa using h)]

theorem restrict_cons_not_mem {a : ℕ} {t u : List ℕ} (h : a∉u) :
    restrict (a::t) u = restrict t u := by
  unfold restrict
  rw [List.filter_cons_of_neg (by simpa using h)]

/-- A cyclic shuffle has exactly the union of both alphabets, and its two
    restrictions are rotations of the respective input words. -/
def ShuffleRel (u v w : List ℕ) : Prop :=
  w.Perm (u++v) ∧ u.IsRotated (restrict w u) ∧ v.IsRotated (restrict w v)

theorem shuffleRel_symm {u v w : List ℕ} (h : ShuffleRel u v w) :
    ShuffleRel v u w := ⟨h.1.trans List.perm_append_comm,h.2.2,h.2.1⟩

theorem shuffleRel_rotate {u v w z : List ℕ} (h : ShuffleRel u v w)
    (r : w.IsRotated z) : ShuffleRel u v z :=
  ⟨r.perm.symm.trans h.1,h.2.1.trans (rotated_filter _ r),h.2.2.trans (rotated_filter _ r)⟩

theorem anchor_sound {a : ℕ} {xs v w : List ℕ} (hn : ((a::xs)++v).Nodup)
    (h : w∈anchor a xs v) : ShuffleRel (a::xs) v w := by
  have hperm := anchor_perm h
  obtain ⟨r,t,hr,ht,rfl⟩ := anchor_mem.mp h
  have hdis : (a::xs).Disjoint v := (List.nodup_append'.mp hn).2.2
  have hdis' (x : ℕ) (hx : x∈a::xs) : x∉v := List.disjoint_left.mp hdis hx
  have hL : restrict t (a::xs) = xs := by
    apply interleave_filter_left _ ht
    · intro z hz; simp [hz]
    · intro z hz
      exact decide_eq_false (fun H => hdis' z H (hr.mem_iff.mpr hz))
  have hR : restrict t v = r := by
    apply interleave_filter_right _ ht
    · intro z hz; exact decide_eq_false (hdis' z (by simp [hz]))
    · intro z hz; exact decide_eq_true (hr.mem_iff.mpr hz)
  refine ⟨hperm,?_,?_⟩
  · have E : restrict (a::t) (a::xs)=a::xs := by
      rw [restrict_cons_mem (by simp),hL]
    rw [E]
  · have E : restrict (a::t) v = r := by
      rw [restrict_cons_not_mem (hdis' a (by simp)),hR]
    rw [E]; exact hr

theorem anchor_complete_at_head {a : ℕ} {xs v t : List ℕ}
    (hn : ((a::xs)++v).Nodup) (h : ShuffleRel (a::xs) v (a::t)) :
    a::t∈anchor a xs v := by
  have ha : a∉v := List.disjoint_left.mp (List.nodup_append'.mp hn).2.2 (by simp)
  have hL : (a::xs).IsRotated (a::restrict t (a::xs)) := by
    have H := h.2.1
    rw [restrict_cons_mem (by simp)] at H
    exact H
  have hEq : restrict t (a::xs)=xs := (anchored_rotation_unique hn.of_append_left hL).symm
  have hR : v.IsRotated (restrict t v) := by
    have H := h.2.2
    rwa [restrict_cons_not_mem ha] at H
  let r := restrict t v
  have hb : t.filter (fun z => !decide (z ∈ a::xs))=r := by
    apply filters_eq_on
    intro z hz
    have hz' : z∈(a::xs)++v := h.1.mem_iff.mp (by simp [hz])
    rw [List.mem_append] at hz'
    rcases hz' with l | r
    · have H : z∉v := List.disjoint_left.mp (List.nodup_append'.mp hn).2.2 l
      simp [l,H]
    · have H : z∉a::xs := fun H => List.disjoint_left.mp (List.nodup_append'.mp hn).2.2 H r
      simp [r,H]
  have hI := interleave_partition (fun z => decide (z∈a::xs)) t
  change Interleaving (restrict t (a::xs)) (t.filter (fun z => !decide (z∈a::xs))) t at hI
  rw [hEq,hb] at hI
  exact anchor_mem.mpr ⟨r,t,hR,hI,rfl⟩

theorem anchor_complete {a : ℕ} {xs v w : List ℕ}
    (hn : ((a::xs)++v).Nodup) (h : ShuffleRel (a::xs) v w) :
    ∃ z∈anchor a xs v, w.IsRotated z := by
  have ha : a∈w := h.1.mem_iff.mpr (by simp)
  obtain ⟨t,ht⟩ := rotate_to_letter ha
  exact ⟨a::t,anchor_complete_at_head hn (shuffleRel_rotate h ht),ht⟩

theorem anchor_unique {a : ℕ} {xs v w z : List ℕ}
    (hn : ((a::xs)++v).Nodup) (hw : w∈anchor a xs v) (hz : z∈anchor a xs v)
    (r : w.IsRotated z) : w=z := by
  have hn' := (anchor_perm hw).nodup_iff.mpr hn
  obtain ⟨r',t,_,_,rfl⟩ := anchor_mem.mp hw
  obtain ⟨s',q,_,_,rfl⟩ := anchor_mem.mp hz
  exact congrArg (List.cons a) (anchored_rotation_unique hn' r)

/-- The enumeration picks the even input as anchor when exactly one is even.
    Empty inputs (allowed as a harmless extension) are shuffle identities. -/
def outputs : List ℕ → List ℕ → List (List ℕ)
  | [], v => [v]
  | a::xs, [] => [a::xs]
  | a::xs, b::ys =>
    if (a::xs : List ℕ).length%2=1 ∧ (b::ys : List ℕ).length%2=0 then
      anchor b ys (a::xs)
    else anchor a xs (b::ys)

theorem outputs_nodup (u v : List ℕ) (h : (u++v).Nodup) : (outputs u v).Nodup := by
  cases u with
  | nil => simp [outputs]
  | cons a xs =>
    cases v with
    | nil => simp [outputs]
    | cons b ys =>
      simp only [outputs]
      split
      · exact anchor_nodup _ _ _ (List.nodup_append_comm.mp h)
      · exact anchor_nodup _ _ _ h

theorem outputs_sound {u v w : List ℕ} (h : (u++v).Nodup)
    (hw : w∈outputs u v) : ShuffleRel u v w := by
  cases u with
  | nil =>
    simp [outputs] at hw
    subst w
    refine ⟨by simp,?_,?_⟩
    · simp [restrict]
    · have H : restrict v v = v := List.filter_eq_self.mpr (fun a ha => by simp [ha])
      rw [H]
  | cons a xs =>
    cases v with
    | nil =>
      simp [outputs] at hw
      subst w
      refine ⟨by simp,?_,?_⟩
      · have H : restrict (a::xs) (a::xs) = a::xs :=
          List.filter_eq_self.mpr (fun b hb => by simp [hb])
        rw [H]
      · simp [restrict]
    | cons b ys =>
      simp only [outputs] at hw
      split at hw
      · exact shuffleRel_symm (anchor_sound (List.nodup_append_comm.mp h) hw)
      · exact anchor_sound h hw

theorem outputs_complete {u v w : List ℕ} (h : (u++v).Nodup)
    (hw : ShuffleRel u v w) : ∃ z∈outputs u v, w.IsRotated z := by
  cases u with
  | nil =>
    refine ⟨v,by simp [outputs],?_⟩
    have H : restrict w v = w := List.filter_eq_self.mpr (fun x hx => by
      have hx' := hw.1.mem_iff.mp hx; simpa using hx')
    exact (H ▸ hw.2.2).symm
  | cons a xs =>
    cases v with
    | nil =>
      refine ⟨a::xs,by simp [outputs],?_⟩
      have H : restrict w (a::xs) = w := List.filter_eq_self.mpr (fun x hx => by
        have hx' := hw.1.mem_iff.mp hx; simpa using hx')
      exact (H ▸ hw.2.1).symm
    | cons b ys =>
      simp only [outputs]
      split
      · exact anchor_complete (List.nodup_append_comm.mp h) (shuffleRel_symm hw)
      · exact anchor_complete h hw

theorem outputs_unique {u v w z : List ℕ} (h : (u++v).Nodup)
    (hw : w∈outputs u v) (hz : z∈outputs u v) (r : w.IsRotated z) : w=z := by
  cases u with
  | nil => simp [outputs] at hw hz; exact hw.trans hz.symm
  | cons a xs =>
    cases v with
    | nil => simp [outputs] at hw hz; exact hw.trans hz.symm
    | cons b ys =>
      simp only [outputs] at hw hz
      split at hw
      · rename_i hc
        simp only [hc, if_true] at hz
        exact anchor_unique (List.nodup_append_comm.mp h) hw hz r
      · rename_i hc
        simp only [hc, if_false] at hz
        exact anchor_unique h hw hz r

end CyclicParity
