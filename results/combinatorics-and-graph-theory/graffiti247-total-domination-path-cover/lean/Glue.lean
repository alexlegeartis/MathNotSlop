import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
namespace Glue
variable {X I : Type} (p : I → List X)
lemma rest (nd : ∀ i, (p i).Nodup)
    (sep : ∀ i j x, x ∈ p i → x ∈ p j → i = j)
    (l : List I) (hl : l.Nodup) : (l.map p).flatten.Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.flatten_cons,List.nodup_append]
    refine ⟨nd i, ih (List.nodup_cons.mp hl).2, ?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨q,hq,hxq⟩ := List.mem_flatten.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact (List.nodup_cons.mp hl).1 ((sep i j x hx hxq).symm ▸ hj)

theorem glue [Fintype I] [DecidableEq I] (R : X → X → Prop)
    (a b : I) (ab : a ≠ b) (z : X)
    (nd : ∀ i, (p i).Nodup)
    (sep : ∀ i j x, x ∈ p i → x ∈ p j → i = j)
    (out : ∀ i, z ∉ p i)
    (cov : ∀ x, x = z ∨ ∃ i, x ∈ p i)
    (good : ∀ i, p i ≠ [] ∧ (p i).IsChain R)
    (link : (p a ++ z :: p b).IsChain R) :
    ∃ ps : List (List X), ps.length = Fintype.card I - 1 ∧
      (∀ q ∈ ps, q ≠ [] ∧ q.IsChain R) ∧ ps.flatten.Nodup ∧ ∀ x, x ∈ ps.flatten := by
  let L := ((Finset.univ.erase a).erase b).toList
  have mem (i : I) : i ∈ L ↔ i ≠ b ∧ i ≠ a := by simp [L]
  have len : L.length = Fintype.card I - 1 - 1 := by
    simp [L,Finset.card_erase_of_mem,ab.symm]
  have H := rest p nd sep (a::b::L) (by simp [mem,ab,L,Finset.nodup_toList])
  have hz : z ∉ (L.map p).flatten := by
    intro he
    obtain ⟨q,hq,hzq⟩ := List.mem_flatten.mp he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact out i hzq
  refine ⟨(p a ++ z :: p b) :: L.map p, ?_, ?_, ?_, ?_⟩
  · have hb : 2 ≤ Fintype.card I := by
      have := Finset.card_le_univ ({a,b} : Finset I)
      simpa [ab] using this
    rw [List.length_cons,List.length_map,len]; omega
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨by simp,link⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact good i
  · simp only [List.map_cons,List.flatten_cons] at H
    rw [List.nodup_append] at H
    rw [List.flatten_cons,List.append_assoc,List.cons_append,List.nodup_append]
    refine ⟨nd a,List.nodup_cons.mpr ⟨by simp [out,hz],H.2.1⟩,?_⟩
    intro x hx y hy he
    subst y
    rcases List.mem_cons.mp hy with rfl|hy
    · exact out a hx
    · exact H.2.2 x hx x hy rfl
  · intro x
    rw [List.flatten_cons,List.append_assoc,List.cons_append]
    rcases cov x with rfl|⟨i,hi⟩
    · simp
    by_cases ha : i = a
    · exact List.mem_append_left _ (ha ▸ hi)
    refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
    by_cases hb : i = b
    · exact List.mem_append_left _ (hb ▸ hi)
    exact List.mem_append_right _ (List.mem_flatten.mpr
      ⟨p i,List.mem_map.mpr ⟨i,(mem i).mpr ⟨hb,ha⟩,rfl⟩,hi⟩)
end Glue
