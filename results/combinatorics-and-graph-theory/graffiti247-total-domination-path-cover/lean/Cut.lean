import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
namespace PathCut
variable {V : Type} {b : ℕ} (tag : V → Option (Fin b))
def seen (l : List V) := (l.filterMap tag).toFinset
def cuts (l : List V) := (l.filter fun v => (tag v).isNone).length
variable {R : V → V → Prop}
lemma one (edge : ∀ x y i j, R x y → tag x = some i → tag y = some j → i = j)
    (l : List V) (h : l.IsChain R) :
    (seen tag l).card ≤ cuts tag l + ((l.head?.bind tag).toList.length) := by
  induction l with
  | nil => simp [seen, cuts]
  | cons x xs ih =>
    have H := ih h.tail
    cases hx : tag x with
    | none =>
      simpa [seen,cuts,hx] using (show (seen tag xs).card ≤ cuts tag xs + 1 from
        H.trans (Nat.add_le_add_left (by cases xs.head?.bind tag <;> simp) _))
    | some i =>
      have add : seen tag (x::xs) = insert i (seen tag xs) := by simp [seen,hx]
      rw [add]
      have C : cuts tag (x::xs) = cuts tag xs := by simp [cuts,hx]
      rw [C]
      change _ ≤ cuts tag xs + (tag x).toList.length
      rw [hx]
      change _ ≤ cuts tag xs + 1
      have bound := Finset.card_insert_le i (seen tag xs)
      cases xs with
      | nil => simp [seen,cuts]
      | cons y ys =>
        cases hy : tag y with
        | none =>
          simp [hy] at H
          omega
        | some j =>
          have e := edge x y i j (List.isChain_cons_cons.mp h).1 hx hy
          have mem : i ∈ seen tag (y::ys) := by simp [seen,hy,e]
          rw [Finset.insert_eq_of_mem mem]
          simpa [hy] using H

theorem cover [Fintype V] [DecidableEq V]
    (edge : ∀ x y i j, R x y → tag x = some i → tag y = some j → i = j)
    (hit : ∀ i, ∃ v, tag v = some i)
    (ps : List (List V)) (paths : ∀ p ∈ ps, List.IsChain R p)
    (nd : ps.flatten.Nodup) (all : ∀ v, v ∈ ps.flatten) :
    b ≤ ps.length + (Finset.univ.filter fun v => tag v = none).card := by
  have B : ∀ qs : List (List V), (∀ p ∈ qs, List.IsChain R p) →
      (seen tag qs.flatten).card ≤ qs.length + cuts tag qs.flatten := by
    intro qs
    induction qs with
    | nil => simp [seen,cuts]
    | cons p qs ih =>
      intro hh
      have A := one tag edge p (hh p (by simp))
      have L : (p.head?.bind tag).toList.length ≤ 1 := by cases p.head?.bind tag <;> simp
      have T := ih (fun q hq => hh q (by simp [hq]))
      have U : seen tag (p ++ qs.flatten) = seen tag p ∪ seen tag qs.flatten := by
        simp [seen]
      have C : cuts tag (p ++ qs.flatten) = cuts tag p + cuts tag qs.flatten := by
        simp [cuts]
      rw [List.flatten_cons, U, C, List.length_cons]
      have := Finset.card_union_le (seen tag p) (seen tag qs.flatten)
      omega
  have S : seen tag ps.flatten = Finset.univ := by
    ext i
    obtain ⟨v,hv⟩ := hit i
    simp only [seen,List.mem_toFinset,List.mem_filterMap,Finset.mem_univ,iff_true]
    exact ⟨v,all v,hv⟩
  have C : cuts tag ps.flatten = (Finset.univ.filter fun v => tag v = none).card := by
    unfold cuts
    rw [← List.toFinset_card_of_nodup (nd.filter _)]
    congr 1
    ext v
    simp only [Finset.mem_univ,Finset.mem_filter,true_and,List.mem_toFinset,List.mem_filter,Option.isNone_iff_eq_none]
    exact ⟨fun h=>h.2,fun h=>⟨all v,h⟩⟩
  have := B ps paths
  simpa [S,C] using this
end PathCut
