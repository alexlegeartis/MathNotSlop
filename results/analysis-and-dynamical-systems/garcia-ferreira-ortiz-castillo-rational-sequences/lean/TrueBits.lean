import Words
namespace RationalSeq
open PrefixGate Set
lemma true_pre (x : Arr) (z : C) (s k : ℕ) (h : bit (pre x z s) k = true) :
    ∃ t, z t=true ∧ (∀ i, x (hits z t) i=false) ∧ k = offset x z t + (t+1) := by
  induction s with
  | zero => simp [pre,bit] at h
  | succ s ih =>
    rw [pre_succ] at h
    by_cases hk : k < (pre x z s).length
    · apply ih
      unfold bit at *
      rwa [List.getElem?_append_left hk] at h
    have he := le_of_not_gt hk
    unfold bit at h
    rw [List.getElem?_append_right he] at h
    by_cases hs : z s = true
    · rw [trueBlock,if_pos hs] at h
      by_cases hl : k - (pre x z s).length < s+1
      · rw [List.getElem?_append_left (by simpa using hl : k - (pre x z s).length <
          (List.replicate (s+1) false).length)] at h
        simp [List.getElem?_replicate,hl] at h
      rw [List.getElem?_append_right (by simpa using le_of_not_gt hl :
          (List.replicate (s+1) false).length ≤ k - (pre x z s).length),List.length_replicate] at h
      by_cases hr : ∃ i, x (hits z s) i=true
      · rw [trueRow_eq_hit _ _ hr,List.getElem?_replicate] at h
        split at h <;> simp at h
      rw [trueRow_eq_miss _ _ hr] at h
      refine ⟨s,hs,by simpa using hr,?_⟩
      unfold offset
      cases e : k - (pre x z s).length - (s+1) with
      | zero => omega
      | succ n => simp [e] at h
    · simp [trueBlock,hs] at h
lemma finite_limit_iff (x : Arr) (z : C) (hz : ¬FiniteBits z) (L : C)
    (he : ∀ s k, k < (pre x z s).length → L k = bit (pre x z s) k) :
    FiniteBits L ↔ EmptyRows x := by
  classical
  have long (k : ℕ) : ∃ s, k < (pre x z s).length := by
    obtain ⟨t,ht,et⟩ := hit_exists hz k
    exact ⟨t+1,lt_of_lt_of_le (by have := hits_le z t; omega) (pre_length_hit x z t ht)⟩
  constructor
  · intro h
    obtain ⟨N,hN⟩ := Set.Finite.bddAbove (show {i | L i=true}.Finite from h)
    apply (Set.finite_Iic N).subset
    intro j hj
    obtain ⟨t,ht,et⟩ := hit_exists hz j
    have hm : ¬∃ i, x j i=true := by
      rintro ⟨i,hi⟩
      exact Bool.false_ne_true ((show x j i=false from hj i).symm.trans hi)
    let k := (pre x z t).length + (t+1)
    have ep : pre x z (t+1) = (pre x z t ++ List.replicate (t+1) false) ++ [true] := by
      rw [pre_succ,trueBlock,if_pos ht,et,trueRow_eq_miss _ _ hm,List.append_assoc]
    have hk : L k = true := by
      rw [he (t+1) k (by rw [ep]; simp [k]),ep,bit,List.getElem?_append_right (by simp [k])]
      simp [k]
    have hb : k ≤ N := hN hk
    have := hits_le z t
    change j ≤ N
    unfold k at hb
    omega
  · intro h
    choose T ht et using hit_exists hz
    apply (Set.Finite.image (fun j => offset x z (T j) + (T j+1))
      (show {j | ∀ i, x j i=false}.Finite from h)).subset
    intro k hk
    obtain ⟨s,hs⟩ := long k
    obtain ⟨t,hz',hr,eq⟩ := true_pre x z s k ((he s k hs).symm.trans hk)
    refine ⟨hits z t,hr,?_⟩
    change offset x z (T (hits z t)) + (T (hits z t)+1) = k
    rw [hit_inj (ht (hits z t)) hz' (et (hits z t))]
    exact eq.symm
end RationalSeq
