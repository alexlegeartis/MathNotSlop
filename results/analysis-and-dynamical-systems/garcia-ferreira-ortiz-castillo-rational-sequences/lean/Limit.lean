import Gate
namespace RationalSeq
open Set Filter Topology
open PrefixGate
noncomputable section
/-- The infinite concatenation when control z has infinitely many hits.
    With finite control, unused coordinates are zero. -/
def limWord (x : Arr) (z : C) : C := by
  classical
  exact fun k => if h : ∃ s, k < (pre x z s).length then PrefixGate.bit (pre x z (Nat.find h)) k else false
lemma lim_eq {x : Arr} {z : C} {s k : ℕ} (h : k<(pre x z s).length) :
    limWord x z k = PrefixGate.bit (pre x z s) k := by
  classical
  let e : ∃ t, k<(pre x z t).length := ⟨s,h⟩
  have he := Nat.find_spec e
  have ht := Nat.find_min' e h
  obtain ⟨v,hv⟩ := pre_append x z ht
  rw [limWord,dif_pos e,hv]
  unfold PrefixGate.bit
  rw [List.getElem?_append_left he]
lemma pad_take_eq (w : W) (k : ℕ) : pad (w.take k)=truncate k (pad w) := by
  funext i
  simp only [pad,PrefixGate.bit,List.getElem?_take,truncate]
  split_ifs <;> rfl
lemma pad_prefix (p q : W) {k : ℕ} (hk : k<p.length) :
    pad (p++q) k = pad p k := by simp [pad,PrefixGate.bit,List.getElem?_append_left hk]
lemma words_near_limit (x : Arr) (z : C) (hz : ¬FiniteBits z) (d : ℕ) :
    ∀ᶠ s in atTop, pad (word x z s) ∈ PiNat.cylinder (limWord x z) d := by
  obtain ⟨t,ht,he⟩ := hit_exists hz d
  have ht' : d≤t := by rw [←he]; exact hits_le z t
  have hlen : d≤(pre x z (t+1)).length := ht'.trans ((Nat.le_succ t).trans (pre_length_hit x z t ht))
  filter_upwards [word_has_prefix x z (t+1)] with s ⟨v,hv⟩
  intro k hk
  have H := hk.trans_le hlen
  rw [lim_eq H,hv,pad_prefix _ _ H]
  rfl
lemma truncated_match {w : W} {B : C} {d k : ℕ}
    (h : pad w ∈ PiNat.cylinder B d) (hk:k≤d) :
    pad (w.take k)=truncate k B := by
  rw [pad_take_eq]
  funext i
  by_cases hi:i<k
  · simp [truncate,hi,h i (hi.trans_le hk)]
  · simp [truncate,hi]
def terminal (x : Arr) (z : C) (s : ℕ) := ((List.range s).flatMap (block x z s)).length
lemma terminal_true (x : Arr) (z : C) (s : ℕ) :
    pad (word x z s) (terminal x z s)=true := by
  simp [pad,PrefixGate.bit,terminal,word,List.getElem?_append_right le_rfl]
lemma terminal_ge (x : Arr) (z : C) (t : ℕ) (h : z t=true) :
    t+1≤terminal x z (t+1) := by
  rw [terminal,List.range_succ,List.flatMap_append,List.flatMap_singleton,block,h]
  simp
  omega
lemma raw_infinite {x : Arr} {z : C} (hz : ¬FiniteBits z) : (raw x z).Infinite := by
  intro hf
  let S : Set ℕ := ⋃ u∈raw x z,{k|u k=true}
  have HH : S.Finite := hf.biUnion fun u hu=>raw_bit hu
  obtain ⟨N,hN⟩ := HH.bddAbove
  obtain ⟨t,ht,he⟩ := hit_exists hz (N+1)
  have ht' : N+1≤t := by rw [←he]; exact hits_le z t
  have H := terminal_ge x z t ht
  have hm : terminal x z (t+1) ∈ S := mem_iUnion.mpr
    ⟨pad (word x z (t+1)),mem_iUnion.mpr ⟨word_mem _ _ _,terminal_true _ _ _⟩⟩
  have := hN hm
  omega
lemma raw_outside_finite {x : Arr} {z : C} (hz : ¬FiniteBits z) (d : ℕ) :
    (raw x z \ PiNat.cylinder (limWord x z) d).Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (words_near_limit x z hz d)
  let T := (⋃ s < N,cuts (word x z s)) ∪ (truncate · (limWord x z)) '' Iio d
  have hT : T.Finite := ((Set.finite_Iio N).biUnion fun s _=>cuts_finite (word x z s)).union
    ((Set.finite_Iio d).image _)
  apply hT.subset
  rintro a ⟨ha,hc⟩
  obtain ⟨s,k,rfl⟩ := mem_iUnion.mp ha
  by_cases hs:s<N
  · exact Or.inl (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,⟨k,rfl⟩⟩⟩)
  · have H := hN s (le_of_not_gt hs)
    have hk : k<d := by
      by_contra! hk
      apply hc
      change pad ((word x z s).take k) ∈ PiNat.cylinder (limWord x z) d
      rw [pad_take_eq]
      intro i hi
      simp [truncate,hi.trans_le hk,H i hi]
    exact Or.inr ⟨k,hk,(truncated_match H hk.le).symm⟩
lemma derivative_raw {x : Arr} {z : C} (hz : ¬FiniteBits z) :
    derivedSet (raw x z) = {limWord x z} := by
  have hsub : derivedSet (raw x z) ⊆ {limWord x z} := by
    intro a ha
    by_contra hne
    obtain ⟨k,hk⟩ : ∃ k,a k≠limWord x z k := by
      by_contra! hf
      exact hne (funext hf)
    let d:=k+1
    have H := (mem_derivedSet.mp ha).nhds_inter
      ((PiNat.isOpen_cylinder (fun _=>Bool) a d).mem_nhds (PiNat.self_mem_cylinder _ _))
    apply Set.Infinite.of_accPt H
    apply (raw_outside_finite hz d).subset
    rintro u ⟨hu,hr⟩
    refine ⟨hr,?_⟩
    intro hc
    exact hk ((hu k (by omega : k<d)).symm.trans (hc k (by omega : k<d)))
  obtain ⟨b,hb⟩ := (raw_infinite hz).exists_accPt_principal
  have hB : b=limWord x z := hsub (mem_derivedSet.mpr hb)
  subst b
  exact le_antisymm hsub (singleton_subset_iff.mpr (mem_derivedSet.mpr hb))
lemma derivative_gate {x : Arr} {z : C} (hz : ¬FiniteBits z) :
    derivedSet (gate x z : Set C)={limWord x z} := by
  rw [gate_coe,derivedSet_closure,derivative_raw hz]
lemma gate_infinite {x : Arr} {z : C} (hz : ¬FiniteBits z) : (gate x z : Set C).Infinite :=
  (raw_infinite hz).mono subset_closure
lemma gate_good_lim {x : Arr} {z : C} (hz : ¬FiniteBits z) :
    (gate x z : Set C) ⊆ FBits ↔ FiniteBits (limWord x z) := by
  rw [gate_coe,closure_eq_self_union_derivedSet,derivative_raw hz,union_subset_iff,singleton_subset_iff]
  exact ⟨fun h=>h.2,fun h=>⟨fun _ hu=>raw_bit hu,h⟩⟩
end
end RationalSeq
