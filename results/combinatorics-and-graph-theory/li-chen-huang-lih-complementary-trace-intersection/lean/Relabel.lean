import Literal
import Mathlib.Logic.Equiv.Fin.Basic
open Finset
namespace Trace
variable {m n k c d : ℕ}
def groundRelabel (h : n≤m) : Ground n (m-n) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (by omega))
def firstBlock (m n : ℕ) : Finset (Fin m) := univ.filter (fun i => i.val<n)
@[simp] lemma relabel_inl (h : n≤m) (i : Fin n) : (groundRelabel h (Sum.inl i)).val=i.val := by simp [groundRelabel]
@[simp] lemma relabel_inr (h : n≤m) (i : Fin (m-n)) : (groundRelabel h (Sum.inr i)).val=n+i.val := by simp [groundRelabel]
lemma trace_relabel (h : n≤m) (u : Finset (Ground n (m-n))) :
    ((u.map (groundRelabel h).toEmbedding) ∩ firstBlock m n).card=u.toLeft.card := by
  let e := groundRelabel h
  let j : Fin n ↪ Fin m := Function.Embedding.inl.trans e.toEmbedding
  have E : u.map e.toEmbedding ∩ firstBlock m n=u.toLeft.map j := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    cases y with
    | inl y =>
      have H : e (Sum.inl y) ∈ firstBlock m n := by simp [firstBlock,e,y.isLt]
      simp only [mem_inter,mem_map_equiv,Equiv.symm_apply_apply, H,and_true]
      constructor
      · intro hu
        exact mem_map.mpr ⟨y,mem_toLeft.mpr hu,rfl⟩
      · rintro h
        obtain ⟨z,hz,hzy⟩ := mem_map.mp h
        have hzy' : z=y := Sum.inl.inj (e.injective hzy)
        simpa [hzy'] using mem_toLeft.mp hz
    | inr y =>
      have H : e (Sum.inr y) ∉ firstBlock m n := by simp [firstBlock,e]
      simp only [mem_inter,H,and_false,false_iff]
      intro h
      obtain ⟨z,hz,hzy⟩ := mem_map.mp h
      have E : Sum.inl z=Sum.inr y := e.injective hzy
      cases E
  rw [E, card_map]
abbrev StraightAvailable (m n k c d : ℕ) :=
  {u : Finset (Fin m) // u.card=k ∧ ((u∩firstBlock m n).card=c ∨ (u∩firstBlock m n).card=d)}
noncomputable def straightEquiv (h : n≤m) :
    Available n (m-n) k c d ≃ StraightAvailable m n k c d := by
  let e := groundRelabel h
  let f : Available n (m-n) k c d → StraightAvailable m n k c d := fun u =>
    ⟨u.val.map e.toEmbedding,by
      rw [card_map,trace_relabel h u.val]
      exact u.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v huv
    have H := congrArg Subtype.val huv
    apply Subtype.ext
    have E := congrArg (fun w : Finset (Fin m) => w.map e.symm.toEmbedding) H
    simpa [f,map_map] using E
  · intro w
    let u := w.val.map e.symm.toEmbedding
    have heq : u.map e.toEmbedding=w.val := by ext x; simp [u]
    have htrace : u.toLeft.card=(w.val∩firstBlock m n).card := by
      rw [← trace_relabel h u,heq]
    have hc : u.card=k := by simp [u,w.property.1]
    refine ⟨⟨u,⟨hc,by rw [htrace]; exact w.property.2⟩⟩,Subtype.ext heq⟩
lemma straight_disjoint (h : n≤m) (u v : Available n (m-n) k c d) :
    Disjoint (straightEquiv h u).val (straightEquiv h v).val ↔ Disjoint u.val v.val := by
  change Disjoint (u.val.map (groundRelabel h).toEmbedding) (v.val.map (groundRelabel h).toEmbedding) ↔ _
  exact Finset.disjoint_map _
end Trace
