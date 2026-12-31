import PolyData

namespace NV

open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K] {n k : ℕ}

/-- The graph map of evaluation of a polynomial on distinct coordinates. -/
noncomputable def graphEmb (a : Fin n ↪ K) (f : P K k) : Fin n ↪ (Fin n × K) where
  toFun i := (i, f.val.eval (a i))
  inj' := fun _ _ h => congrArg Prod.fst h

noncomputable def facet (a : Fin n ↪ K) (f : P K k) : Finset (Fin n × K) :=
  Finset.univ.map (graphEmb a f)

@[simp] lemma mem_facet (a : Fin n ↪ K) (f : P K k) (v : Fin n × K) :
    v ∈ facet a f ↔ v.2 = f.val.eval (a v.1) := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    change (i, f.val.eval (a i)) = v at hi
    rw [← hi]
  · intro h
    apply Finset.mem_map.mpr
    exact ⟨v.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩

@[simp] lemma facet_card (a : Fin n ↪ K) (f : P K k) : (facet a f).card = n := by
  simp [facet]

noncomputable def agree (a : Fin n ↪ K) (f g : P K k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => f.val.eval (a i) = g.val.eval (a i))

@[simp] lemma mem_agree (a : Fin n ↪ K) (f g : P K k) (i : Fin n) :
    i ∈ agree a f g ↔ f.val.eval (a i) = g.val.eval (a i) := by
  classical
  simp [agree]

lemma intersection_eq (a : Fin n ↪ K) (f g : P K k) :
    (facet a f ∩ facet a g : Finset (Fin n × K)) = (agree a f g).map (graphEmb a f) := by
  classical
  ext v
  simp only [Finset.mem_inter, mem_facet, Finset.mem_map, mem_agree]
  constructor
  · rintro ⟨hf, hg⟩
    exact ⟨v.1, hf.symm.trans hg, Prod.ext rfl hf.symm⟩
  · rintro ⟨i, hi, h⟩
    change (i, f.val.eval (a i)) = v at h
    rw [← h]
    exact ⟨rfl, hi⟩

lemma intersection_card (a : Fin n ↪ K) (f g : P K k) :
    (facet a f ∩ facet a g : Finset (Fin n × K)).card = (agree a f g).card := by
  rw [intersection_eq, Finset.card_map]

lemma agree_le (a : Fin n ↪ K) {f g : P K k} (hfg : f ≠ g) : (agree a f g).card ≤ k := by
  classical
  let r : K[X] := f.val - g.val
  have hr : r ≠ 0 := by
    intro h
    exact hfg (Subtype.ext (sub_eq_zero.mp h))
  have hroot : ((agree a f g).map a).val ⊆ r.roots := by
    intro x hx
    have hx' : x ∈ (agree a f g).map a := hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx'
    apply (Polynomial.mem_roots hr).mpr
    change r.eval (a i) = 0
    change (f.val - g.val).eval (a i) = 0
    rw [eval_sub, sub_eq_zero]
    exact (mem_agree a f g i).mp hi
  calc
    (agree a f g).card = ((agree a f g).map a).card := (Finset.card_map _).symm
    _ ≤ r.natDegree := Polynomial.card_le_degree_of_subset_roots hroot
    _ ≤ k := (natDegree_sub_le _ _).trans (max_le (bounded f) (bounded g))

lemma facet_injective (a : Fin n ↪ K) (hkn : k < n) :
    Function.Injective (facet (k := k) a) := by
  classical
  intro f g h
  by_contra hn
  have hh := agree_le a hn
  rw [← intersection_card, h, Finset.inter_self, facet_card] at hh
  exact (not_le_of_gt hkn) hh

/-- Every subset of an evaluation graph is the image of its selected indices. -/
lemma select_indices (a : Fin n ↪ K) (f : P K k) {G : Finset (Fin n × K)}
    (hG : G ⊆ facet a f) : ∃ I : Finset (Fin n), I.map (graphEmb a f) = G ∧ I.card = G.card := by
  classical
  let I := Finset.univ.filter (fun i => graphEmb a f i ∈ G)
  have h : I.map (graphEmb a f) = G := by
    ext v
    simp only [Finset.mem_map, I, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hv
      have he := (mem_facet a f v).mp (hG hv)
      have eq : graphEmb a f v.1 = v := Prod.ext rfl he.symm
      exact ⟨v.1, eq.symm ▸ hv, eq⟩
  exact ⟨I, h, by rw [← h, Finset.card_map]⟩

/-- All k-subsets of any facet arise by exact intersection with a distinct polynomial. -/
lemma exact_intersection (a : Fin n ↪ K) (f : P K k) (G : Finset (Fin n × K))
    (hG : G ⊆ facet a f) (hcard : G.card = k) :
    ∃ g : P K k, g ≠ f ∧ (facet a f ∩ facet a g : Finset (Fin n × K)) = G := by
  classical
  obtain ⟨I, hI, hc⟩ := select_indices a f hG
  have hIk : I.card = k := hc.trans hcard
  refine ⟨change a f I hIk, change_ne a f I hIk, ?_⟩
  have hagree : agree a f (change a f I hIk) = I := by
    ext i
    rw [mem_agree, eval_change_iff]
  rw [intersection_eq, hagree, hI]

end NV
