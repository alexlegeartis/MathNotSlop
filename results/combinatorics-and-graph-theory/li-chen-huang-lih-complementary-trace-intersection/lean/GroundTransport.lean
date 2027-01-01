import Relabel
import ActualBoundary
open Finset
namespace Trace
variable {m n k c d : ℕ}
noncomputable def straightImage (h : n≤m) (S : Finset (Available n (m-n) k c d)) :
    Finset (StraightAvailable m n k c d) := S.map (straightEquiv h).toEmbedding
def StraightValid (S : Finset (StraightAvailable m n k c d)) :=
  ∀ u∈S,∀ v∈S,¬Disjoint u.val v.val
def StraightMax (S : Finset (StraightAvailable m n k c d)) :=
  StraightValid S ∧ ∀ T : Finset (StraightAvailable m n k c d), StraightValid T → T.card≤S.card
lemma straight_valid (h : n≤m) (S : Finset (Available n (m-n) k c d)) :
    StraightValid (straightImage h S) ↔ ActualValid S := by
  let e : Available n (m-n) k c d ≃ StraightAvailable m n k c d := straightEquiv h
  constructor
  · intro H u hu v hv hd
    apply H (e u) (mem_map.mpr ⟨u,hu,rfl⟩) (e v) (mem_map.mpr ⟨v,hv,rfl⟩)
    exact (straight_disjoint h u v).mpr hd
  · intro H u hu v hv hd
    obtain ⟨u',hu',rfl⟩ := mem_map.mp hu
    obtain ⟨v',hv',rfl⟩ := mem_map.mp hv
    exact H u' hu' v' hv' ((straight_disjoint h u' v').mp hd)
lemma straight_max (h : n≤m) (S : Finset (Available n (m-n) k c d)) :
    StraightMax (straightImage h S) ↔ ActualMax S := by
  let e : Available n (m-n) k c d ≃ StraightAvailable m n k c d := straightEquiv h
  constructor
  · rintro ⟨H,Hm⟩
    refine ⟨(straight_valid h S).mp H,fun T ht => ?_⟩
    have H := Hm _ ((straight_valid h T).mpr ht)
    simpa [straightImage] using H
  · rintro ⟨H,Hm⟩
    refine ⟨(straight_valid h S).mpr H,fun T ht => ?_⟩
    let T' := T.map e.symm.toEmbedding
    have E : straightImage h T'=T := by ext w; simp [straightImage,T',e]
    have V : ActualValid T' := (straight_valid h T').mp (by rwa [E])
    have hh := Hm T' V
    simpa [straightImage,T'] using hh
lemma straight_card (h : n≤m) (S : Finset (Available n (m-n) k c d)) :
    (straightImage h S).card=S.card := card_map _
lemma straight_star (h : n≤m) (i : Ground n (m-n)) :
    straightImage h (actualStar (k:=k) (c:=c) (d:=d) i) =
    univ.filter (fun w : StraightAvailable m n k c d => groundRelabel h i∈w.val) := by
  classical
  ext w
  let e : Available n (m-n) k c d ≃ StraightAvailable m n k c d := straightEquiv h
  change w∈(actualStar i).map e.toEmbedding ↔ _
  rw [mem_map_equiv]; simp only [mem_filter,mem_univ,true_and]
  have E : ((e.symm w).val.map (groundRelabel h).toEmbedding)=w.val :=
    congrArg Subtype.val (e.apply_symm_apply w)
  rw [← E]
  simp [actualStar,mem_map_equiv]
lemma straight_low (h : n≤m) :
    straightImage h (univ.filter (fun u : Available n (m-n) k c d => u.val.toLeft.card=d)) =
    univ.filter (fun u : StraightAvailable m n k c d => (u.val∩firstBlock m n).card=d) := by
  classical
  ext w
  let e : Available n (m-n) k c d ≃ StraightAvailable m n k c d := straightEquiv h
  change w∈(univ.filter _).map e.toEmbedding ↔ _
  rw [mem_map_equiv]
  simp only [mem_filter,mem_univ,true_and]
  have E : ((e.symm w).val.map (groundRelabel h).toEmbedding)=w.val :=
    congrArg Subtype.val (e.apply_symm_apply w)
  rw [← E,trace_relabel h]
lemma straight_tot (h : n≤m) : straightImage h (univ : Finset (Available n (m-n) k c d))=univ := by
  ext u; simp [straightImage,mem_map_equiv]
lemma map_compl_compat (h : n≤m) (u : Finset (Ground n (m-n))) :
    uᶜ.map (groundRelabel h).toEmbedding = (u.map (groundRelabel h).toEmbedding)ᶜ := by
  ext x; simp [mem_map_equiv]
def StraightPairPick (S : Finset (StraightAvailable m n k c d)) :=
  (∀ w : StraightAvailable m n k c d, ∃ v : StraightAvailable m n k c d, v.val=w.valᶜ) ∧
  ∀ w v : StraightAvailable m n k c d, v.val=w.valᶜ → (w∈S ↔ v∉S)
lemma straight_pair (h : n≤m) (S : Finset (Available n (m-n) k c d)) :
    StraightPairPick (straightImage h S) ↔ ActualPairPick S := by
  let e : Available n (m-n) k c d ≃ StraightAvailable m n k c d := straightEquiv h
  let g := groundRelabel h
  have E (w : Available n (m-n) k c d) : (e w).val=w.val.map g.toEmbedding := rfl
  have EqComp (u v : Available n (m-n) k c d) :
      (e v).val=(e u).valᶜ ↔ v.val=u.valᶜ := by
    rw [E,E,← map_compl_compat h]
    exact ⟨fun h => Finset.map_injective _ h,congrArg (fun x : Finset (Ground n (m-n)) => x.map g.toEmbedding)⟩
  have Emem (u : Available n (m-n) k c d) : (e u)∈straightImage h S ↔ u∈S := by simp [straightImage,e,mem_map_equiv]
  constructor
  · intro H
    constructor
    · intro u; obtain ⟨v,hv⟩ := H.1 (e u)
      exact ⟨e.symm v,(EqComp u _).mp (by simpa using hv)⟩
    · intro u v huv
      simpa only [Emem] using H.2 (e u) (e v) ((EqComp u v).mpr huv)
  · intro H
    constructor
    · intro u; obtain ⟨v,hv⟩ := H.1 (e.symm u)
      refine ⟨e v,?_⟩
      simpa using (EqComp (e.symm u) v).mpr hv
    · intro u v huv
      have hh := H.2 (e.symm u) (e.symm v) ((EqComp _ _).mp (by simpa using huv))
      have h1 := Emem (e.symm u); have h2 := Emem (e.symm v)
      simpa only [Equiv.apply_symm_apply] using h1.trans (hh.trans (not_congr h2).symm)
end Trace
