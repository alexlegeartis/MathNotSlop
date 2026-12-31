import Stabilization
namespace Taxicab
open Multiset

def weightParts (k E : ℕ) : Set (Multiset ℕ) :=
  {s | (∀ w ∈ s, ∃ i : ℕ, 2 ≤ i ∧ w = weight k i) ∧ s.sum = E}

theorem weight_inj {k : ℕ} (hk : 0 < k) : Set.InjOn (weight k) {i : ℕ | 2 ≤ i} := by
  intro a ha b hb he
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have ha' : 1 ≤ a^k := by have hp := Nat.le_pow (a:=a) hk; omega
  have hb' : 1 ≤ b^k := by have hp := Nat.le_pow (a:=b) hk; omega
  unfold weight at he
  have hpow : a^k = b^k := by omega
  rcases lt_trichotomy a b with hab | hab | hab
  · have := Nat.pow_lt_pow_left hab (by omega : k ≠ 0)
    omega
  · exact hab
  · have := Nat.pow_lt_pow_left hab (by omega : k ≠ 0)
    omega

theorem weighted_image {k E : ℕ} :
    weightParts k E = Multiset.map (weight k) '' parts k E := by
  ext s
  constructor
  · intro hs
    let f := Function.invFunOn (weight k) {i : ℕ | 2 ≤ i}
    let t := s.map f
    have hmap : t.map (weight k) = s := by
      unfold t
      rw [Multiset.map_map]
      have h := Multiset.map_congr (f:=weight k ∘ f) (g:=id) rfl
        (fun w hw => by
          obtain ⟨i,hi,he⟩ := hs.1 w hw
          change weight k (f w) = w
          rw [he]
          exact Function.invFunOn_apply_eq (f:=weight k) (s:={i : ℕ | 2 ≤ i}) hi)
      simpa using h
    refine ⟨t, ⟨?_, ?_⟩, hmap⟩
    · intro i hi
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hi
      obtain ⟨a, ha, he⟩ := hs.1 w hw
      rw [he]
      exact Function.invFunOn_apply_mem (f:=weight k) (s:={i : ℕ | 2 ≤ i}) ha
    · rw [excess,hmap,hs.2]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_,ht.2⟩
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
    exact ⟨i,ht.1 i hi,rfl⟩

theorem literal_count {k E : ℕ} (hk : 0 < k) :
    (weightParts k E).ncard = P k E := by
  classical
  rw [weighted_image, P]
  apply Set.InjOn.ncard_image
  intro s hs t ht he
  let f := Function.invFunOn (weight k) {i : ℕ | 2 ≤ i}
  have hf : ∀ a : ℕ, 2 ≤ a → f (weight k a) = a :=
    fun a ha => (weight_inj hk).leftInvOn_invFunOn ha
  have hleft (u : Multiset ℕ) (hu : ∀ a ∈ u, 2 ≤ a) : (u.map (weight k)).map f = u := by
    rw [Multiset.map_map]
    have h := Multiset.map_congr (f:=f ∘ weight k) (g:=id) rfl
      (fun a ha => hf a (hu a ha))
    simpa using h
  have hh := congrArg (Multiset.map f) he
  rwa [hleft s hs.1,hleft t ht.1] at hh

def weightLimited (k j E : ℕ) : Set (Multiset ℕ) :=
  {s | s ∈ weightParts k E ∧ s.card ≤ j}

theorem weighted_limited_image (k j E : ℕ) :
    weightLimited k j E = Multiset.map (weight k) '' limited k j E := by
  ext s
  constructor
  · intro hs
    have him := hs.1
    rw [weighted_image] at him
    obtain ⟨t,ht,he⟩ := him
    refine ⟨t, ⟨ht,?_⟩, he⟩
    rw [← card_map (weight k) t,he]
    exact hs.2
  · rintro ⟨t,ht,rfl⟩
    refine ⟨?_,?_⟩
    · rw [weighted_image]
      exact ⟨t,ht.1,rfl⟩
    · simpa using ht.2

theorem literal_limited_count {k j E : ℕ} (hk : 0 < k) :
    (weightLimited k j E).ncard = Pj k j E := by
  rw [weighted_limited_image, Pj]
  apply Set.InjOn.ncard_image
  intro s hs t ht he
  let f := Function.invFunOn (weight k) {i : ℕ | 2 ≤ i}
  have hf : ∀ a : ℕ, 2 ≤ a → f (weight k a) = a :=
    fun a ha => (weight_inj hk).leftInvOn_invFunOn ha
  have hleft (u : Multiset ℕ) (hu : ∀ a ∈ u, 2 ≤ a) : (u.map (weight k)).map f = u := by
    rw [Multiset.map_map]
    have h := Multiset.map_congr (f:=f ∘ weight k) (g:=id) rfl
      (fun a ha => hf a (hu a ha))
    simpa using h
  have hh := congrArg (Multiset.map f) he
  rwa [hleft s hs.1.1,hleft t ht.1.1] at hh

def summandMultisets (k j L : ℕ) : Set (Multiset ℕ) :=
  {s | (∀ n ∈ s, ∃ a : ℕ, 1 ≤ a ∧ n = a^k) ∧ s.card=j ∧ s.sum=L}

theorem power_image (k j L : ℕ) :
    summandMultisets k j L = Multiset.map (fun a : ℕ => a^k) '' reprs k j L := by
  ext s
  constructor
  · intro hs
    let f := Function.invFunOn (fun a : ℕ => a^k) {a : ℕ | 1 ≤ a}
    let t := s.map f
    have hmap : t.map (fun a : ℕ => a^k) = s := by
      unfold t
      rw [Multiset.map_map]
      have h := Multiset.map_congr (f:=(fun a : ℕ => a^k) ∘ f) (g:=id) rfl
        (fun w hw => by
          obtain ⟨a,ha,he⟩ := hs.1 w hw
          change (f w)^k = w
          rw [he]
          exact Function.invFunOn_apply_eq (f:=fun a : ℕ => a^k) (s:={a : ℕ | 1 ≤ a}) ha)
      simpa using h
    refine ⟨t,⟨?_,?_,?_⟩,hmap⟩
    · intro a ha
      obtain ⟨w, hw, rfl⟩ := mem_map.mp ha
      obtain ⟨b,hb,he⟩ := hs.1 w hw
      rw [he]
      exact Function.invFunOn_apply_mem (f:=fun a : ℕ => a^k) (s:={a : ℕ | 1 ≤ a}) hb
    · simp [t,hs.2.1]
    · rw [powerSum,hmap,hs.2.2]
  · rintro ⟨t, ht,rfl⟩
    refine ⟨?_,by simpa using ht.2.1,ht.2.2⟩
    intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hw
    exact ⟨a,ht.1 a ha,rfl⟩

theorem literal_repr_count {k j L : ℕ} (hk : 0 < k) :
    (summandMultisets k j L).ncard = (reprs k j L).ncard := by
  rw [power_image]
  apply Set.ncard_image_of_injective
  apply Multiset.map_injective
  intro a b he
  rcases lt_trichotomy a b with hab | hab | hab
  · have := Nat.pow_lt_pow_left hab (by omega : k ≠ 0)
    exact False.elim (this.ne he)
  · exact hab
  · have := Nat.pow_lt_pow_left hab (by omega : k ≠ 0)
    exact False.elim (this.ne he.symm)

theorem literal_bijection_count {k j E : ℕ} (hk : 0 < k) :
    (summandMultisets k j (j+E)).ncard = (weightLimited k j E).ncard := by
  rw [literal_repr_count hk, repr_count, literal_limited_count hk]

-- The stronger exact statement uses literal weighted-part multisets as in the paper.
theorem literal_stabilization (waring : PositiveWaring) (k m : ℕ)
    (hk : 2 ≤ k) (hm : 2 ≤ m) :
    {E | (weightParts k E).ncard = m}.Finite ∧
    ∃ J : ℕ, 1 ≤ J ∧ ∀ j, J ≤ j →
      exactValues k j m = (fun E => j+E) '' {E | (weightParts k E).ncard = m} := by
  have hA : {E | (weightParts k E).ncard = m} = A k m := by
    ext E
    change (weightParts k E).ncard = m ↔ P k E = m
    rw [literal_count (by omega : 0 < k)]
  rw [hA]
  exact stabilization waring k m hk hm

end Taxicab
