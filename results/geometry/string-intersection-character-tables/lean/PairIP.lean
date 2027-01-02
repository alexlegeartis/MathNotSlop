import Model
namespace StringIP
open Subgroup Set
variable {G : Type*} [Group G] [Finite G]
lemma sq_order_two {x:G} (h:orderOf x=2) : x*x=1 := by
  have H := pow_orderOf_eq_one x
  rwa [h,pow_two] at H
lemma order_two_ne {x:G} (h:orderOf x=2) : x≠1 := by
  intro e; rw [e,orderOf_one] at h; omega
lemma zpowers_two {x y:G} (hx:x*x=1) (h:y∈Subgroup.zpowers x) : y=1 ∨ y=x := by
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff y x).mp (mem_powers_iff_mem_zpowers.mpr h)
  have H (k:ℕ) : x^k=1 ∨ x^k=x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; rcases ih with h|h <;> simp [h,hx]
  rw [←hk]; exact H k
lemma inf_zpowers_two {x y:G} (hx:x*x=1) (hy:y*y=1) (hxy:x≠y) :
    Subgroup.zpowers x ⊓ Subgroup.zpowers y=⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  have h1 := zpowers_two hx hg.1
  have h2 := zpowers_two hy hg.2
  rcases h1 with h|h
  · exact h
  rcases h2 with h'|h'
  · exact h'
  · exact False.elim (hxy (h.symm.trans h'))
variable {n:ℕ}
lemma IPon_pair (r:Fin n→G) (a b:Fin n) (h:Inv r) (hne:r a≠r b) :
    IPon r {a,b} := by
  intro I J hI hJ
  by_cases hIJ:I⊆J
  · rw [inf_eq_left.mpr (gen_mono hIJ),Finset.inter_eq_left.mpr hIJ]
  by_cases hJI:J⊆I
  · rw [inf_eq_right.mpr (gen_mono hJI),Finset.inter_eq_right.mpr hJI]
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hIJ
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hJI
  have hij : i≠j := fun e=>hi' (e ▸ hj)
  have hh : i=a∧j=b ∨ i=b∧j=a := by
    have H1 := hI hi; have H2 := hJ hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at H1 H2
    rcases H1 with h1|h1 <;> rcases H2 with h2|h2 <;> first | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩ | exact False.elim (hij (h1.trans h2.symm))
  have ij : r i≠r j := by rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact hne; exact Ne.symm hne
  have cover : ({a,b}:Finset (Fin n))={i,j} := by
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · ext u; simp [or_comm]
  have iI : I={i} := by
    apply Finset.Subset.antisymm
    · intro k hk
      have := hI hk; rw [cover] at this
      simp only [Finset.mem_insert,Finset.mem_singleton] at this
      rcases this with e|e
      · simp [e]
      · exact False.elim (hj' (e ▸ hk))
    · simpa using hi
  have jJ : J={j} := by
    apply Finset.Subset.antisymm
    · intro k hk
      have := hJ hk; rw [cover] at this
      simp only [Finset.mem_insert,Finset.mem_singleton] at this
      rcases this with e|e
      · exact False.elim (hi' (e ▸ hk))
      · simp [e]
    · simpa using hj
  rw [iI,jJ,gen_single,gen_single,inf_zpowers_two (h i).1 (h j).1 ij]
  have E : ({i}:Finset (Fin n)) ∩ {j}=∅ := by
    ext k; simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,
      iff_false]; rintro ⟨rfl,rfl⟩; exact hij rfl
  rw [E,gen_empty]
end StringIP
