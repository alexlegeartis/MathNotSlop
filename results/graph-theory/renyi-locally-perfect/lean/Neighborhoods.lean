import WeightedPerfect
open scoped BigOperators
namespace LocalRenyi
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem independent_perfect (adj : ι → Finset ι) (s : Finset ι)
    (h : ∀ j∈s, ∀ k∈s, j≠k → k∉adj j) : PerfectOn adj s := by
  intro t ht K H
  by_cases he : t.Nonempty
  · obtain ⟨i,hi⟩ := he
    have Kpos : 0<K := by
      have cl : Clique adj {i} := by simp [Clique]
      have hh : 1≤K := by simpa using H {i} (by simpa) cl
      omega
    let k₀ : Fin K := ⟨0,Kpos⟩
    let f : Fin K → Finset ι := fun k=> if k=k₀ then t else ∅
    refine ⟨f, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k=k₀ <;> simp [f,hk]
    · intro k j hj b hb hne
      by_cases hk : k=k₀
      · simp only [f,hk,if_true] at hj hb
        exact h j (ht hj) b (ht hb) hne
      · simp [f,hk] at hj
    · intro j hj
      have Eq (k : Fin K) : (if j∈f k then (1:ℕ) else 0) =
                             (if k=k₀ then 1 else 0) := by
        by_cases hk : k=k₀ <;> simp [f,hk,hj]
      simp only [Eq]
      simp
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    subst t
    exact ⟨fun _=>∅,by simp,by simp,by simp⟩

theorem triangle_free_locally_perfect (adj : ι → Finset ι)
    (h : ∀ i,∀ j∈adj i,∀ k∈adj i,j≠k → k∉adj j) :
    ∀ i, PerfectOn adj (adj i) :=
  fun i => independent_perfect adj (adj i) (h i)

/-- The textbook consequence of weak perfect graph theorem for co-bipartite graphs. -/
def CoBipartitePerfect (adj : ι → Finset ι) : Prop :=
  ∀ s a b : Finset ι, a∪b=s → Clique adj a → Clique adj b → PerfectOn adj s

theorem line_graph_locally_perfect {ν : Type} [DecidableEq ν]
    (ends : ι → Finset ν) (hcard : ∀ i,(ends i).card=2)
    (adj : ι→Finset ι)
    (line : ∀ i j,j∈adj i ↔ i≠j ∧ (ends i∩ends j).Nonempty)
    (weakPerfect : CoBipartitePerfect adj) : ∀ i,PerfectOn adj (adj i) := by
  intro i
  obtain ⟨u,v,_,hev⟩ := Finset.card_eq_two.1 (hcard i)
  let a := (adj i).filter (fun j=>u∈ends j)
  let b := (adj i).filter (fun j=>v∈ends j)
  refine weakPerfect (adj i) a b ?_ ?_ ?_
  · ext j
    simp only [a,b,Finset.mem_union,Finset.mem_filter]
    constructor
    · exact fun h=>h.elim And.left And.left
    · intro hj
      obtain ⟨w,hw⟩ := ((line i j).1 hj).2
      rw [Finset.mem_inter,hev,Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl
      · exact Or.inl ⟨hj,hw.2⟩
      · exact Or.inr ⟨hj,hw.2⟩
  · intro j hj k hk hh
    exact (line j k).2 ⟨hh, u, Finset.mem_inter.2
      ⟨(Finset.mem_filter.1 hj).2,(Finset.mem_filter.1 hk).2⟩⟩
  · intro j hj k hk hh
    exact (line j k).2 ⟨hh, v, Finset.mem_inter.2
      ⟨(Finset.mem_filter.1 hj).2,(Finset.mem_filter.1 hk).2⟩⟩

#print axioms triangle_free_locally_perfect
#print axioms line_graph_locally_perfect
end LocalRenyi
