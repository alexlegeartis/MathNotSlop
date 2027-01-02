import Model
open Finset
namespace StringIP
variable {G : Type*} [Group G] {n : ℕ}
def Consecutive (K : Finset (Fin n)) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, ∀ k, i ≤ k → k ≤ j → k ∈ K
def Ends (K : Finset (Fin n)) (a b : Fin n) : Prop :=
  a ∈ K ∧ b ∈ K ∧ a < b ∧ ∀ k ∈ K, a ≤ k ∧ k ≤ b
def EndInput (G : Type*) [Group G] : Prop :=
  ∀ {m : ℕ} (r : Fin m → G), Inv r → IsString r →
    ∀ K : Finset (Fin m), Consecutive K → ∀ a b, Ends K a b →
    IPon r (K.erase a) → IPon r (K.erase b) →
    gen r (K.erase a) ⊓ gen r (K.erase b) = gen r (K.erase a ∩ K.erase b) → IPon r K
lemma small_IP (r : Fin n → G) (K : Finset (Fin n))
    (hs : ∀ a ∈ K, ∀ b ∈ K, a=b) : IPon r K := by
  intro I J hi hj
  have m {A B : Finset (Fin n)} (e : A ⊆ B) : gen r A ≤ gen r B :=
    Subgroup.closure_mono (Set.image_mono (show (A : Set (Fin n)) ⊆ B from e))
  by_cases s : I ⊆ J
  · rw [inf_eq_left.mpr (m s),inter_eq_left.mpr s]
  · obtain ⟨i,ii,ij⟩ := not_subset.mp s
    have t : J ⊆ I := by
      intro j jj
      exact (hs i (hi ii) j (hj jj)) ▸ ii
    rw [inf_eq_right.mpr (m t),inter_eq_right.mpr t]
theorem end_test (e : EndInput G) (r : Fin n → G) (hv : Inv r) (hs : IsString r)
    (ht : ∀ K : Finset (Fin n), Consecutive K → ∀ a b, Ends K a b →
      gen r (K.erase a) ⊓ gen r (K.erase b) = gen r (K.erase a ∩ K.erase b)) : IP r := by
  have allK : ∀ K : Finset (Fin n), Consecutive K → IPon r K := by
    intro K
    induction K using Finset.strongInductionOn with
    | _ K ih =>
      intro hk
      by_cases h : K.Nonempty
      · let a := K.min' h
        let b := K.max' h
        have ha : a ∈ K := min'_mem _ _
        have hb : b ∈ K := max'_mem _ _
        have bounds : ∀ k ∈ K, a ≤ k ∧ k ≤ b :=
          fun k h' => ⟨min'_le K k h',le_max' K k h'⟩
        rcases (bounds a ha).2.eq_or_lt with he|he
        · apply small_IP
          intro i hi j hj
          have hi' := bounds i hi
          have hj' := bounds j hj
          omega
        have ends : Ends K a b := ⟨ha,hb,he,bounds⟩
        refine e r hv hs K hk a b ends (ih _ (erase_ssubset ha) ?_) (ih _ (erase_ssubset hb) ?_) (ht K hk a b ends)
        · intro i hi j hj k hik hkj
          obtain ⟨nia,ii⟩ := mem_erase.mp hi
          have ai := (bounds i ii).1
          exact mem_erase.mpr ⟨by omega,hk i ii j (mem_erase.mp hj).2 k hik hkj⟩
        · intro i hi j hj k hik hkj
          obtain ⟨njb,jj⟩ := mem_erase.mp hj
          have jb := (bounds j jj).2
          exact mem_erase.mpr ⟨by omega,hk i (mem_erase.mp hi).2 j jj k hik hkj⟩
      · exact small_IP r K (fun a ha => (h ⟨a,ha⟩).elim)
  intro I J
  exact allK univ (fun _ _ _ _ k _ _ => mem_univ k) I J (subset_univ _) (subset_univ _)
end StringIP
