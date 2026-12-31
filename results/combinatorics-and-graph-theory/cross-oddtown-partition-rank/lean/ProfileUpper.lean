import ProfileLower
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

def blockAssignmentOK {k m : ℕ} (P : Part k) (t : NB P → Fin m) (a : Fin k) (j : Fin m) : Prop :=
  ∀ h : NB P, P.part a = h.1 → t h = j

theorem assignment_condition {k m : ℕ} (P : Part k) (i : Fin k → Fin m) (t : NB P → Fin m) :
    (∀ a, blockAssignmentOK P t a (i a)) ↔ P ≤ equalityPart i ∧ t = fun h => i (rep h) := by
  constructor
  · intro H
    have Ht : t = fun h => i (rep h) := funext fun h => H (rep h) h (part_rep h)
    refine ⟨?_,Ht⟩
    apply (refines_equality_iff P i).mpr
    intro a b hb
    by_cases h : 2 ≤ (P.part a).card
    · let B : NB P := ⟨P.part a,mem_filter.mpr ⟨P.part_mem.mpr (mem_univ _),h⟩⟩
      exact (H a B rfl).symm.trans (H b B (part_eq_of_related hb))
    · rw [part_singleton P a h,mem_singleton] at hb
      rw [hb]
  · rintro ⟨H,rfl⟩ a h hh
    exact (refines_equality_iff P i).mp H (rep h) a (by
      rw [part_rep h, ← hh]; exact P.mem_part (mem_univ _))

abbrev MainElem (k m p : ℕ) (c : Part k → ZMod p) :=
  Σ P : Part k, Fin (c P).val × (NB P → Fin m)
abbrev Ground (k m p s : ℕ) (c : Part k → ZMod p) :=
  MainElem k m p c ⊕ (Fin k × Fin s)

def groundMem {k m p s : ℕ} (c : Part k → ZMod p)
    (priv : Fin m ↪ Finset (Fin s)) (a : Fin k) (j : Fin m) : Ground k m p s c → Prop
  | Sum.inl ⟨P,_,t⟩ => blockAssignmentOK P t a j
  | Sum.inr (b,z) => a=b ∧ z ∈ priv j

theorem ground_card {k m p s : ℕ} (c : Part k → ZMod p) :
    Fintype.card (Ground k m p s c) = (∑ P : Part k, (c P).val * m^(bcount P)) + k*s := by
  classical
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, nb_card]

noncomputable def familyGround {k m p s : ℕ} (c : Part k → ZMod p)
    (priv : Fin m ↪ Finset (Fin s)) (a : Fin k) (j : Fin m) : Finset (Ground k m p s c) := by
  classical
  exact univ.filter (groundMem c priv a j)

theorem mem_familyGround {k m p s : ℕ} (c : Part k → ZMod p)
    (priv : Fin m ↪ Finset (Fin s)) (a : Fin k) (j : Fin m) (z : Ground k m p s c) :
    z ∈ familyGround c priv a j ↔ groundMem c priv a j z := by
  classical simp [familyGround]

theorem familyGround_injective {k m p s : ℕ} (c : Part k → ZMod p)
    (priv : Fin m ↪ Finset (Fin s)) (a : Fin k) :
    Function.Injective (familyGround c priv a) := by
  intro i j h
  apply priv.injective
  ext z
  have he : Sum.inr (a,z) ∈ familyGround c priv a i ↔ Sum.inr (a,z) ∈ familyGround c priv a j := by rw [h]
  simpa only [mem_familyGround, groundMem, true_and ] using he

theorem private_not_all {k m p s : ℕ} (hk : 2 ≤ k) (c : Part k → ZMod p)
    (priv : Fin m ↪ Finset (Fin s)) (i : Fin k → Fin m) (b : Fin k) (z : Fin s) :
    ¬∀ a, groundMem c priv a (i a) (Sum.inr (b,z)) := by
  intro H
  have h0 := (H ⟨0,by omega⟩).1
  have h1 := (H ⟨1,by omega⟩).1
  have he : (0:ℕ)=1 := congrArg Fin.val (h0.trans h1.symm)
  omega

noncomputable def groundIndicator {k m p s : ℕ} (c : Part k → ZMod p)
    (priv : Fin m ↪ Finset (Fin s)) (i : Fin k → Fin m) (z : Ground k m p s c) : ZMod p := by
  classical
  exact if ∀ a, groundMem c priv a (i a) z then 1 else 0

theorem ground_intersection_sum {k m p s : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (f c : Part k → ZMod p) (H : ZetaExpansion f c)
    (priv : Fin m ↪ Finset (Fin s)) (i : Fin k → Fin m) :
    (∑ z : Ground k m p s c, groundIndicator c priv i z) =
      f (equalityPart i) := by
  classical
  simp only [groundIndicator, Fintype.sum_sum_type]
  have hprivate : (∑ z : Fin k × Fin s,
    if ∀ a, groundMem c priv a (i a) (Sum.inr z) then (1:ZMod p) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    exact if_neg (private_not_all hk c priv i z.1 z.2)
  rw [hprivate,add_zero,Fintype.sum_sigma]
  rw [H, lowerSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P hP
  rw [Fintype.sum_prod_type]
  simp only [groundMem, assignment_condition]
  by_cases h : P ≤ equalityPart i
  · simp only [h, true_and, if_true]
    have hs : (∑ t : NB P → Fin m, if t = (fun h => i (rep h)) then (1:ZMod p) else 0) = 1 := by simp
    rw [hs]
    simp
  · simp [h]

noncomputable def familyOnFin {k m p s : ℕ} (c : Part k → ZMod p)
    (priv : Fin m ↪ Finset (Fin s)) :
    Fin k → Fin m → Finset (Fin (Fintype.card (Ground k m p s c))) :=
  fun a j => (familyGround c priv a j).map (Fintype.equivFin _).toEmbedding

theorem familyOnFin_injective {k m p s : ℕ} (c : Part k → ZMod p)
    (priv : Fin m ↪ Finset (Fin s)) (a : Fin k) :
    Function.Injective (familyOnFin c priv a) := by
  intro i j h
  apply familyGround_injective c priv a
  exact Finset.map_injective (Fintype.equivFin _).toEmbedding h

theorem familyOnFin_intersection {k m p s : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (f c : Part k → ZMod p) (H : ZetaExpansion f c)
    (priv : Fin m ↪ Finset (Fin s)) (i : Fin k → Fin m) :
    (intersectionSize (familyOnFin c priv) i : ZMod p) = f (equalityPart i) := by
  classical
  rw [natCast_intersection, ← ground_intersection_sum hk f c H priv i]
  apply (Fintype.sum_equiv (Fintype.equivFin (Ground k m p s c)).symm _ _ ?_)
  intro z
  have hh : (∀ a, z ∈ familyOnFin c priv a (i a)) ↔
      ∀ a, groundMem c priv a (i a) ((Fintype.equivFin (Ground k m p s c)).symm z) := by
    simp only [familyOnFin, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro H' a
      obtain ⟨g,hg,he⟩ := H' a
      have hge : g = (Fintype.equivFin (Ground k m p s c)).symm z := by
        exact (Equiv.eq_symm_apply _).mpr he
      rw [← hge]
      exact (mem_familyGround _ _ _ _ _).mp hg
    · intro H' a
      exact ⟨_,(mem_familyGround _ _ _ _ _).mpr (H' a),Equiv.apply_symm_apply _ _⟩
  simp only [groundIndicator, hh]

theorem private_embedding (m s : ℕ) (hm : m ≤ 2^s) : Nonempty (Fin m ↪ Finset (Fin s)) := by
  let E := Fintype.equivFin (Finset (Fin s))
  have hc : m ≤ Fintype.card (Finset (Fin s)) := by simpa using hm
  exact ⟨(Fin.castLEEmb hc).trans E.symm.toEmbedding⟩

theorem partition_profile_upper {k m p s : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (f : Part k → ZMod p) (hm : m ≤ 2^s) :
    let n := (∑ P : Part k, (coeff f P).val * m^(bcount P)) + k*s
    ∃ A : Fin k → Fin m → Finset (Fin n),
      (∀ a, Function.Injective (A a)) ∧ ∀ i, (intersectionSize A i : ZMod p) = f (equalityPart i) := by
  classical
  obtain ⟨priv⟩ := private_embedding m s hm
  dsimp only
  rw [← ground_card (s:=s) (coeff f)]
  exact ⟨familyOnFin (coeff f) priv, fun a => familyOnFin_injective _ _ a,
    familyOnFin_intersection hk f _ (coeff_expansion f) priv⟩

end CrossOddtown

