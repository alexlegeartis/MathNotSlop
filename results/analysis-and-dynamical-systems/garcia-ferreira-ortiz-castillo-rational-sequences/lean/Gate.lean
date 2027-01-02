import Words
import Mathlib.Topology.Perfect
namespace RationalSeq
open Set Filter Topology
open PrefixGate
noncomputable section
def pad (w : W) : C := PrefixGate.bit w
def cuts (w : W) : Set C := Set.range fun k : ℕ => pad (w.take k)
def raw (x : Arr) (z : C) : Set C := ⋃ s, cuts (word x z s)
def gate (x : Arr) (z : C) : K C :=
  ⟨⟨closure (raw x z),isClosed_closure.isCompact⟩,⟨pad [],subset_closure (mem_iUnion.mpr ⟨0,⟨0,by simp [pad]⟩⟩)⟩⟩
lemma gate_coe (x : Arr) (z : C) : (gate x z : Set C) = closure (raw x z) := rfl
lemma pad_finite (w : W) : FiniteBits (pad w) := by
  apply (Set.finite_lt_nat w.length).subset
  intro k hk
  change k < w.length
  by_contra hn
  change PrefixGate.bit w k=true at hk
  simp [PrefixGate.bit,List.getElem?_eq_none (by omega : w.length≤k)] at hk
lemma cuts_finite (w : W) : (cuts w).Finite := by
  apply ((Set.finite_Iic w.length).image (fun k : ℕ=>pad (w.take k))).subset
  rintro _ ⟨k,rfl⟩
  refine ⟨min k w.length,mem_Iic.mpr (min_le_right _ _),?_⟩
  apply congrArg pad
  by_cases hk:k≤w.length
  · rw [min_eq_left hk]
  · rw [min_eq_right (by omega),List.take_of_length_le le_rfl,List.take_of_length_le (by omega)]
lemma raw_bit {x : Arr} {z : C} {u : C} (h : u∈raw x z) : FiniteBits u := by
  obtain ⟨s,k,rfl⟩ := mem_iUnion.mp h
  exact pad_finite _
lemma word_mem (x : Arr) (z : C) (s : ℕ) : pad (word x z s) ∈ raw x z := by
  refine mem_iUnion.mpr ⟨s,⟨(word x z s).length,?_⟩⟩
  simp [List.take_of_length_le]
lemma finite_stage_meet {x y : Arr} {z v : C} {N d : ℕ}
    (hN : d≤N) (past : ∀ j<d,(∃ k,x j k=true) → seen x j N)
    (hxy : ∀ j<N,∀ k<N,y j k=x j k) (hz : ∀ k<N,v k=z k) (u : C) :
    meet (raw y v) d u ↔ ∃ s≤N, meet (cuts (word x z s)) d u := by
  constructor
  · rintro ⟨a,ha,hu⟩
    obtain ⟨s,k,rfl⟩ := mem_iUnion.mp ha
    by_cases hs:s≤N
    · refine ⟨s,hs,pad ((word x z s).take k),⟨k,rfl⟩,?_⟩
      rwa [word_same_before hs hxy hz] at hu
    · have R := word_rel hN (by omega : N≤s) past hxy hz
      obtain ⟨l,hl⟩ := PrefixGate.matchCut R k
      refine ⟨N,le_rfl,pad ((word x z N).take l),⟨l,rfl⟩,?_⟩
      intro i hi
      exact (hl i hi).symm.trans (hu i hi)
  · rintro ⟨s,hs,a,ha,hu⟩
    refine ⟨a,mem_iUnion.mpr ⟨s,?_⟩,hu⟩
    rw [word_same_before hs hxy hz]
    exact ha
theorem gate_cont : Continuous (fun q : Arr×C => gate q.1 q.2) := by
  apply prefix_cont
  rintro ⟨x,z⟩ d
  obtain ⟨N,hN,past⟩ := choose_N x d
  filter_upwards [input_near x z N] with q H
  intro u
  rw [gate_coe,gate_coe,meet_closure,meet_closure]
  exact (finite_stage_meet hN past H.1 H.2 u).trans
    (finite_stage_meet hN past (fun _ _ _ _=>rfl) (fun _ _=>rfl) u).symm
lemma finite_support_tail {z : C} (hz : FiniteBits z) :
    ∃ N, ∀ t≥N,z t=false := by
  have H := hz.bddAbove
  obtain ⟨N,hN⟩ := H
  refine ⟨N+1,?_⟩
  intro t ht
  cases h:z t
  · rfl
  · exact False.elim (by have := hN h; omega)
lemma blocks_eventually (x : Arr) (z : C) (N : ℕ) :
    ∀ᶠ s in atTop, ∀ t∈Finset.range N, block x z s t=trueBlock x z t := by
  rw [Finset.eventually_all]
  intro t _
  filter_upwards [row_eventually x (hits z t)] with s h
  simp [block,trueBlock,h]
lemma word_has_prefix (x : Arr) (z : C) (N : ℕ) :
    ∀ᶠ s in atTop, ∃ v, word x z s=pre x z N ++ v := by
  filter_upwards [blocks_eventually x z N,eventually_ge_atTop N] with s h hs
  have E : (List.range N).flatMap (block x z s) = pre x z N :=
    List.flatMap_congr (fun t ht=>h t (by simpa using ht))
  have R : List.range s = List.range N ++ (List.range (s-N)).map (N+·) := by
    simpa [Nat.add_sub_of_le hs] using (List.range_add (n:=N) (m:=s-N))
  unfold word
  rw [R,List.flatMap_append,E,List.append_assoc]
  exact ⟨_,rfl⟩
lemma word_eventually_constant {x : Arr} {z : C} (hz : FiniteBits z) :
    ∃ w : W, ∀ᶠ s in atTop, word x z s=w := by
  obtain ⟨N,hN⟩ := finite_support_tail hz
  refine ⟨pre x z N ++ [true],?_⟩
  filter_upwards [blocks_eventually x z N,eventually_ge_atTop N] with s h hs
  have E : (List.range N).flatMap (block x z s) = pre x z N :=
    List.flatMap_congr (fun t ht=>h t (by simpa using ht))
  have J : (List.range (s-N)).flatMap (fun t=>block x z s (N+t))=[] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t _
    have he := hN (N+t) (by omega)
    simp [block,he]
  have R : List.range s = List.range N ++ (List.range (s-N)).map (N+·) := by
    simpa [Nat.add_sub_of_le hs] using (List.range_add (n:=N) (m:=s-N))
  unfold word
  rw [R,List.flatMap_append,List.flatMap_map,E,J,List.append_nil]
lemma gate_finite {x : Arr} {z : C} (hz : FiniteBits z) :
    (gate x z : Set C).Finite ∧ (gate x z : Set C) ⊆ FBits := by
  obtain ⟨w,hw⟩ := word_eventually_constant (x:=x) hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  have hf : (raw x z).Finite := by
    apply ((Set.finite_Iic N).biUnion fun s _=>cuts_finite (word x z s)).subset
    rintro u hu
    obtain ⟨s,hs⟩ := mem_iUnion.mp hu
    by_cases he:s≤N
    · exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨he,hs⟩⟩
    · exact mem_iUnion.mpr ⟨N,mem_iUnion.mpr ⟨mem_Iic.mpr le_rfl,by rw [hN _ (by omega)] at hs; rwa [hN N le_rfl]⟩⟩
  rw [gate_coe,hf.isClosed.closure_eq]
  exact ⟨hf,fun _ hu=>raw_bit hu⟩
end
end RationalSeq
