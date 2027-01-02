import Ideals
open Finset
namespace Pouzet
variable {n : ℕ} {E : Type*} [DecidableEq E] {f : Finset E → FD n}
variable (h : AgeMap f)
include h

theorem pair_color (x y : E) (hne : x ≠ y) : ∃ i : Fin n, f {x,y} = colorClass i :=
  color_exists _ (by rw [rank_eq h]; simp [hne])

noncomputable def col (x y : E) (hne : x ≠ y) : Fin n := Classical.choose (pair_color h x y hne)

theorem col_spec {x y : E} (hne : x ≠ y) : f {x,y} = colorClass (col h x y hne) :=
  Classical.choose_spec (pair_color h x y hne)

theorem col_sym {x y : E} (hne : x ≠ y) : col h x y hne = col h y x hne.symm := by
  apply color_inj
  rw [← col_spec h, ← col_spec h]
  rw [pair_comm]

theorem pair_exists (T : Finset E) (i : Fin n) : colorClass i ≤ f T ↔ ∃ x ∈ T, ∃ y ∈ T, ∃ hne : x ≠ y, col h x y hne = i := by
  constructor
  · intro l
    obtain ⟨S,hs,he⟩ := (below h (colorClass i) T).mp l
    have hc := rank_eq h S
    rw [he,color_rank] at hc
    obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hc.symm
    refine ⟨x,hs (by simp),y,hs (by simp),hne,?_⟩
    exact color_inj ((col_spec h hne).symm.trans he)
  · rintro ⟨x,hx,y,hy,hne,e⟩
    apply (below h (colorClass i) T).mpr
    refine ⟨{x,y},by simp [insert_subset_iff,hx,hy],?_⟩
    rw [col_spec h hne,e]

theorem triangle_flat {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ i j : Fin n, i ≠ j ∧ f {x,y,z} = flat {i,j} := by
  have hc : rank (f {x,y,z}) = 3 := by rw [rank_eq h]; simp [hxy,hxz,hyz]
  obtain ⟨S,he⟩ := flat_small (f {x,y,z}) (by omega) (by omega)
  rw [he,flat_rank] at hc
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (show S.card=2 by omega)
  exact ⟨i,j,hij,he⟩

omit h in
theorem pairs_in_triple {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (P : Finset E) :
    P ⊆ {x,y,z} ∧ P.card = 2 ↔ P = {x,y} ∨ P = {x,z} ∨ P = {y,z} := by
  constructor
  · rintro ⟨hs,hp⟩
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hp
    have hu := hs (show u ∈ ({u,v}:Finset E) by simp)
    have hv := hs (show v ∈ ({u,v}:Finset E) by simp)
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> simp_all [pair_comm]
  · rintro (rfl|rfl|rfl) <;> simp_all [insert_subset_iff]

theorem edge_count {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (i : Fin n) :
    count f {x,y,z} (colorClass i) =
      (if col h x y hxy = i then 1 else 0) +
      (if col h x z hxz = i then 1 else 0) +
      (if col h y z hyz = i then 1 else 0) := by
  classical
  have hp : ({x,y}:Finset E) ≠ {x,z} := by
    intro e
    have T : y ∈ ({x,z}:Finset E) := e ▸ (by simp : y ∈ ({x,y}:Finset E))
    simp [hxy.symm,hyz] at T
  have hq : ({x,y}:Finset E) ≠ {y,z} := by
    intro e
    have T : x ∈ ({y,z}:Finset E) := e ▸ (by simp : x ∈ ({x,y}:Finset E))
    simp [hxy,hxz] at T
  have hr : ({x,z}:Finset E) ≠ {y,z} := by
    intro e
    have T : x ∈ ({y,z}:Finset E) := e ▸ (by simp : x ∈ ({x,z}:Finset E))
    simp [hxy,hxz] at T
  have E : (({x,y,z}:Finset E).powerset.filter (fun T => f T = colorClass i)) =
      ({({x,y}:Finset E),{x,z},{y,z}}:Finset (Finset E)).filter (fun T => f T = colorClass i) := by
    ext T
    simp only [mem_filter,mem_powerset,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ht,he⟩
      have HC := rank_eq h T
      rw [he,color_rank] at HC
      exact ⟨(pairs_in_triple hxy hxz hyz T).mp ⟨ht,HC.symm⟩,he⟩
    · rintro ⟨ht,he⟩
      exact ⟨((pairs_in_triple hxy hxz hyz T).mpr ht).1,he⟩
  unfold count
  rw [E]
  simp only [filter_insert,filter_singleton,col_spec h hxy,col_spec h hxz,col_spec h hyz,color_inj.eq_iff]
  split_ifs <;> simp_all [card_insert_of_notMem,hp,hq,hr]

theorem triangle_colors {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {i j : Fin n}
    (he : f {x,y,z} = flat {i,j}) :
    ({col h x y hxy,col h x z hxz,col h y z hyz}:Finset (Fin n)) = {i,j} := by
  classical
  ext k
  have H := pair_exists h ({x,y,z}:Finset E) k
  rw [he,colorClass,flat_le,singleton_subset_iff] at H
  constructor
  · intro hk
    simp only [mem_insert,mem_singleton] at hk
    apply H.mpr
    rcases hk with rfl | rfl | rfl
    · exact ⟨x,by simp,y,by simp,hxy,rfl⟩
    · exact ⟨x,by simp,z,by simp,hxz,rfl⟩
    · exact ⟨y,by simp,z,by simp,hyz,rfl⟩
  · intro hk
    obtain ⟨u,hu,v,hv,hn,hh⟩ := H.mp hk
    simp only [mem_insert,mem_singleton] at hu hv ⊢
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
    all_goals first | contradiction | exact Or.inl hh.symm | exact Or.inr (Or.inl hh.symm) | exact Or.inr (Or.inr hh.symm) | rw [col_sym h hn] at hh; first | exact Or.inl hh.symm | exact Or.inr (Or.inl hh.symm) | exact Or.inr (Or.inr hh.symm)

end Pouzet
