import Scope
open Set Topology TopologicalSpace
namespace RationalSeq
-- Only use for Polish ambients X,Y, by Lavrentiev.
def AbsP (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∀ A : Set X, ∀ B : Set Y, (↥A ≃ₜ ↥B) → P3 A → P3 B
def AbsD (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∀ n : ℕ, 0<n → ∀ A : Set X, ∀ B : Set Y, (↥A ≃ₜ ↥B) → D2 n A → D2 n B
-- BKO Thm 2.1(6), Polish Z
def BKOupper (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ n : ℕ, 0<n → ∀ X : Set Z, FSigma X → D2 n (A n X)
def StrictP : Prop := ∃ S : Set C, P3 S ∧ ¬P3 Sᶜ
lemma pPull {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) {S : Set Y} (hs : P3 S) : P3 (f ⁻¹' S) := by
  obtain ⟨F,hF,rfl⟩ := hs
  refine ⟨fun i j => f ⁻¹' F i j,fun i j => (hF i j).preimage hf,?_⟩
  simp only [preimage_iInter,preimage_iUnion]
lemma notP_all (hc : Covering C) (hp : StrictP) {n : ℕ} (hn : 0<n) : ¬P3 (A n FBits) := by
  obtain ⟨S,hS,hs⟩ := hp
  have hv : P3 (univ : Set C) := by
    refine ⟨fun _ _=>univ,fun _ _=>isClosed_univ,?_⟩
    ext x
    simp only [mem_univ,mem_iInter,mem_iUnion,true_iff]
    exact fun _=>⟨0,trivial⟩
  have hd : D2 n Sᶜ := by
    refine ⟨fun i => if i=0 then S else univ,?_,?_,?_⟩
    · intro i j hij
      by_cases hj : j=0
      · have : i=0 := by omega
        simp [this,hj]
      · simp [hj]
    · intro i
      by_cases h : i=0 <;> simp [h,hS,hv]
    · ext x
      simp only [mem_compl_iff,mem_iUnion,mem_diff,exists_prop]
      constructor
      · intro hx
        refine ⟨0,hn,?_⟩
        simp [hx]
      · rintro ⟨j,hj,h⟩
        by_cases e : j=0
        · simpa [e] using h.2
        · simp [show 2*j≠0 by omega] at h
  obtain ⟨f,hf,he⟩ := reduction hc rowE hn _ hd
  intro h
  apply hs
  rw [← he]
  exact pPull hf h
lemma notP (hc : Covering C) (hp : StrictP) : ¬P3 (A 1 FBits) := notP_all hc hp (by decide)
abbrev Sc (X : Type*) [TopologicalSpace X] := ↥(A 1 (univ : Set X))
theorem question {I : Type} [TopologicalSpace I] (hc : Covering C) (hp : StrictP)
    (q : ℚ ≃ₜ ↥FBits)
    (hi : P3 (A 1 (univ : Set I))) (hab : AbsP (K I) (K C)) :
    ¬ Nonempty (Sc I ≃ₜ Sc ℚ) := by
  rintro ⟨e⟩
  let f : ℚ → C := fun x => (q x).val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp q.isEmbedding
  have h : range f = FBits := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact (q y).property,
      fun hx => ⟨q.symm ⟨x,hx⟩,by simp [f]⟩⟩
  have eq := A_embedding_homeo hf 1
  rw [h] at eq
  exact notP hc hp (hab _ _ (e.trans eq) hi)
lemma bits_fs : FSigma FBits := by
  obtain ⟨f,hf⟩ := bits_countable.exists_eq_range (show FBits.Nonempty from
    ⟨fun _ => false,by simp [FBits,FiniteBits]⟩)
  exact ⟨fun i => {f i},fun i => isClosed_singleton,by rw [hf]; ext; simp [eq_comm]⟩
theorem levels (hc : Covering C) (hs : StrictInput) (hu : BKOupper C)
    (hd : AbsD (K C) (K C)) {n m : ℕ} (hn : 0<n) (hm : n<m) :
    D2 n (A n FBits) ∧ ¬Nonempty (↥(A n FBits) ≃ₜ ↥(A m FBits)) := by
  have ha := hu n hn _ bits_fs
  exact ⟨ha,separates hs hc hm _ ha (hd n hn)⟩
end RationalSeq
