import SourceShuffle

namespace CyclicParity

/-- Positive distinct labels as required by the source, with the empty word. -/
def Positive (u : List ℕ) : Prop := ∀ x∈u, 0<x
def Valid (u : List ℕ) : Prop := u.Nodup ∧ Positive u

theorem ranked_map_order (f : ℕ→ℕ) (u : List ℕ)
    (h : ∀ a∈u,∀ b∈u,f a<f b ↔ a<b) :
    ranked (u.map f)=ranked u := by
  unfold ranked
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  change 1+below (f a) (u.map f) = 1+below a u
  rw [below_map_local f a u (fun b hb => h b hb a ha)]

theorem nodup_map_order (f : ℕ→ℕ) (u : List ℕ) (hn : u.Nodup)
    (h : ∀ a∈u,∀ b∈u,f a<f b ↔ a<b) : (u.map f).Nodup := by
  apply hn.map_on
  intro a ha b hb E
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have H := (h a ha b hb).mpr hl; omega
  · have H := (h b hb a ha).mpr hl; omega

/-- Source's permutation-statistic definition: rotation invariance and equal
    values on equal standardizations of positive distinct words. -/
def SourceCyclicStatistic {α : Type*} (s : List ℕ→α) : Prop :=
  (∀ u v, Valid u → Valid v → u.IsRotated v → s u=s v) ∧
  (∀ u v, Valid u → Valid v → ranked u=ranked v → s u=s v)

/-- Source's compatibility on disjoint positive-label permutations. The
    output list is proved to represent every cyclic shuffle exactly once. -/
def SourceCompatible {α : Type*} (s : List ℕ→α) : Prop :=
  ∀ u v u' v', Valid (u++v) → Valid (u'++v') →
    u.length=u'.length → v.length=v'.length → s u=s u' → s v=s v' →
    ((outputs u v).map s).Perm ((outputs u' v').map s)

/-- Source's descent statistic, using the full cyclic descent multiset. -/
def SourceDescentStatistic {α : Type*} (s : List ℕ→α) : Prop :=
  ∀ u v, Valid u → Valid v → u.length=v.length →
    (descProfile u).Perm (descProfile v) → s u=s v

theorem source_outputs_valid {u v w : List ℕ} (H : Valid (u++v))
    (hw : w∈outputs u v) : Valid w := by
  have P := (outputs_sound H.1 hw).1
  exact ⟨P.nodup_iff.mpr H.1,fun x hx => H.2 x (P.mem_iff.mp hx)⟩

theorem source_outputs_sound {u v w : List ℕ} (H : Valid (u++v))
    (hw : w∈outputs u v) : SourceShuffleRel u v w :=
  (sourceShuffle_equiv H.1).mpr (outputs_sound H.1 hw)

theorem source_outputs_complete {u v w : List ℕ} (H : Valid (u++v))
    (hw : SourceShuffleRel u v w) : ∃ z∈outputs u v,w.IsRotated z :=
  outputs_complete H.1 ((sourceShuffle_equiv H.1).mp hw)

theorem source_outputs_unique {u v w z : List ℕ} (H : Valid (u++v))
    (hw : w∈outputs u v) (hz : z∈outputs u v) (r : w.IsRotated z) : w=z :=
  outputs_unique H.1 hw hz r

theorem source_sign_statistic : SourceCyclicStatistic cycSign := by
  constructor
  · intro u v hu hv h
    exact cycSign_isRotated hu.1 h
  · intro u v hu hv h
    rw [←ranked_stat cycSign_statistic u hu.1,←ranked_stat cycSign_statistic v hv.1,h]

theorem source_sign_compatible : SourceCompatible cycSign := by
  intro u v u' v' H H' hu hv h1 h2
  exact cycSign_compatible u v u' v' H.1 H'.1 hu hv h1 h2

theorem witnessA_valid (k : ℕ) : Valid (witnessA k) := by
  refine ⟨witnessA_nodup k,?_⟩
  intro x hx
  unfold witnessA at hx
  rcases List.mem_append.mp hx with h | h
  · simp at h; omega
  · have H := (List.mem_range'_1.mp h).1; omega

theorem witnessB_valid (k : ℕ) : Valid (witnessB k) := by
  refine ⟨witnessB_nodup k,?_⟩
  intro x hx
  unfold witnessB at hx
  rcases List.mem_append.mp hx with h | h
  · simp at h; omega
  · have H := (List.mem_range'_1.mp h).1; omega

theorem source_witnesses_every_odd_length (n : ℕ) (hn : 5≤n) (hodd : n%2=1) :
    ∃ u v, Valid u ∧ Valid v ∧ u.length=n ∧ v.length=n ∧
      (descProfile u).Perm (descProfile v) ∧ cycSign u≠cycSign v := by
  let k := n-5
  refine ⟨witnessA k,witnessB k,witnessA_valid k,witnessB_valid k,?_,?_,?_,?_⟩
  · simp [k] <;> omega
  · simp [k] <;> omega
  · apply (descent_profile_equiv _ _).mp
    rw [witness_descs]
  · exact witness_signs k (by dsimp [k] <;> omega)

theorem source_sign_not_descent : ¬ SourceDescentStatistic cycSign := by
  intro H
  obtain ⟨u,v,hu,hv,hu5,hv5,he,hn⟩ := source_witnesses_every_odd_length 5 (by decide) (by decide)
  exact hn (H u v hu hv (hu5.trans hv5.symm) he)

/-- Exact negative answer to Q6.4 on the positive-integer labels and the
    full source descent multiset, not merely the extension to Nat. -/
theorem source_question_6_4_negative :
    ∃ s : List ℕ→ℤ, SourceCyclicStatistic s ∧ SourceCompatible s ∧ ¬ SourceDescentStatistic s :=
  ⟨cycSign,source_sign_statistic,source_sign_compatible,source_sign_not_descent⟩

/-- Transport a statistic on positive integers to all natural-number labels
    without any additional hypothesis on its behavior at zero. -/
def shifted (u : List ℕ) : List ℕ := u.map (fun x=>x+1)
def liftPositive {α : Type*} (s : List ℕ→α) (u : List ℕ) : α := s (shifted u)

@[simp] theorem shifted_length (u : List ℕ) : (shifted u).length=u.length := by simp [shifted]

theorem shifted_valid (u : List ℕ) (hn : u.Nodup) : Valid (shifted u) := by
  refine ⟨hn.map (fun a b E => by omega),?_⟩
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  omega

theorem ranked_shifted (u : List ℕ) : ranked (shifted u)=ranked u :=
  ranked_map_order _ _ (fun a _ b _ => by omega)

theorem liftPositive_statistic {α : Type*} (s : List ℕ→α) (hs : SourceCyclicStatistic s) :
    CyclicStatistic (liftPositive s) := by
  constructor
  · intro u v hu h
    exact hs.1 (shifted u) (shifted v) (shifted_valid u hu)
      (shifted_valid v (h.nodup_iff.mp hu)) (h.map _)
  · intro u hu f h
    apply hs.2 (shifted (u.map f)) (shifted u)
      (shifted_valid _ (nodup_map_order f u hu h)) (shifted_valid _ hu)
    rw [ranked_shifted,ranked_shifted,ranked_map_order f u h]

theorem liftPositive_compatible {α : Type*} (s : List ℕ→α) (hc : SourceCompatible s) :
    Compatible (liftPositive s) := by
  intro u v u' v' H H' hu hv h1 h2
  have Hs : Valid (shifted u++shifted v) := by
    simpa [shifted,List.map_append] using shifted_valid (u++v) H
  have Hs' : Valid (shifted u'++shifted v') := by
    simpa [shifted,List.map_append] using shifted_valid (u'++v') H'
  have P := hc (shifted u) (shifted v) (shifted u') (shifted v') Hs Hs'
    (by simpa using hu) (by simpa using hv) h1 h2
  change ((outputs u v).map (fun x => s (x.map (fun y => y+1)))).Perm
    ((outputs u' v').map (fun x => s (x.map (fun y => y+1))))
  simpa [shifted,outputs_map,List.map_map,Function.comp_def] using P

/-- Companion sharpness theorem applies to every statistic satisfying only
    the source's positive-label conditions. No extra compatibility assumption
    at label zero is used. -/
theorem source_minimal_length_five {α : Type*} (s : List ℕ→α)
    (hs : SourceCyclicStatistic s) (hc : SourceCompatible s) {u v : List ℕ}
    (hu : Valid u) (hv : Valid v) (he : u.length=v.length) (hn : u.length≤4)
    (hd : (descProfile u).Perm (descProfile v)) : s u=s v := by
  have E := minimal_length_five (liftPositive s) (liftPositive_statistic s hs)
    (liftPositive_compatible s hc) hu.1 hv.1 he hn ((descent_profile_equiv _ _).mpr hd)
  have hu' : liftPositive s u=s u := hs.2 (shifted u) u (shifted_valid _ hu.1) hu (ranked_shifted _)
  have hv' : liftPositive s v=s v := hs.2 (shifted v) v (shifted_valid _ hv.1) hv (ranked_shifted _)
  exact hu'.symm.trans (E.trans hv')

end CyclicParity
