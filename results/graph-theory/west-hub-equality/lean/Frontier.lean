module
public import Base

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

noncomputable def frontier (C S : Finset V) : Finset V := by
  classical
  exact C.filter fun x => x∉S ∧ Meets G x S

@[simp] theorem mem_frontier {C S : Finset V} {x : V} :
    x∈frontier G C S ↔ x∈C ∧ x∉S ∧ Meets G x S := by
  classical
  simp [frontier]

variable {G}
theorem frontier_subset {C S : Finset V} : frontier G C S ⊆ C :=
  fun _ h => (mem_frontier G).mp h |>.1

theorem frontier_insert_card {C S : Finset V} {x y : V}
    (hx : x∈frontier G C S) (hyC : y∈C)
    (hyS : y∉S) (hyF : y∉frontier G C S) (e : G.Adj x y) :
    (frontier G C S).card ≤ (frontier G C (insert x S)).card := by
  classical
  have hxS := ((mem_frontier G).mp hx).2.1
  have hxy : y≠x := fun h => hyF (h.symm ▸ hx)
  have hy : y∈frontier G C (insert x S) := (mem_frontier G).mpr
    ⟨hyC, by simp [hxy,hyS], x, by simp, e.symm⟩
  have hs : insert y ((frontier G C S).erase x) ⊆ frontier G C (insert x S) := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hy
    · obtain ⟨hne,hf⟩ := mem_erase.mp hw
      obtain ⟨hwC,hwS,hm⟩ := (mem_frontier G).mp hf
      exact (mem_frontier G).mpr ⟨hwC,by simp [hne,hwS],meets_mono hm (subset_insert _ _)⟩
  have hh := card_le_card hs
  rw [card_insert_of_notMem (by simp [hyF]), card_erase_of_mem hx] at hh
  have hp := card_pos.mpr ⟨x,hx⟩
  omega

/-- Starting at a connected subset, enlarge it to a connected dominating
subset without reducing its exterior frontier. -/
theorem grow_core {C S : Finset V} (hC : Conn G C) (hSC : S⊆C)
    (hS : Conn G S) :
    ∃ D⊆C, S⊆D ∧ Conn G D ∧ (∀ x∈C, x∉D → Meets G x D) ∧
      D.card + (frontier G C S).card ≤ C.card := by
  classical
  suffices hh : ∀ n : ℕ, ∀ T : Finset V, C.card - T.card = n →
      T⊆C → Conn G T →
      ∃ D⊆C, T⊆D ∧ Conn G D ∧ (∀ x∈C, x∉D → Meets G x D) ∧
        D.card + (frontier G C T).card ≤ C.card from hh _ _ rfl hSC hS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T ht hTC hT
    by_cases hd : ∀ x∈C, x∉T → Meets G x T
    · have hF : frontier G C T = C \ T := by
        ext x
        simp only [mem_frontier,mem_sdiff]
        exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,hd x h.1 h.2⟩⟩
      refine ⟨T,hTC,subset_refl _,hT,hd,?_⟩
      rw [hF]
      have := card_sdiff_add_card_eq_card hTC
      omega
    · push_neg at hd
      obtain ⟨u,huC,huT,huM⟩ := hd
      let F := frontier G C T
      have hTF : T∪F ⊆ C := union_subset hTC frontier_subset
      have hTFn : (T∪F).Nonempty := hT.1.mono subset_union_left
      have huTF : u∉T∪F := by simp [F,huT,huM]
      obtain ⟨x,hx,y,hyC,hyTF,e⟩ := conn_cross hC hTF hTFn ⟨u,huC,huTF⟩
      have hyT : y∉T := fun h => hyTF (mem_union_left _ h)
      have hyF : y∉F := fun h => hyTF (mem_union_right _ h)
      have hxF : x∈F := by
        rcases mem_union.mp hx with hxT | hxF
        · exact False.elim (hyF ((mem_frontier G).mpr ⟨hyC,hyT,x,hxT,e.symm⟩))
        · exact hxF
      have hxT : x∉T := ((mem_frontier G).mp hxF).2.1
      have hxC : x∈C := frontier_subset hxF
      have hM : Meets G x T := ((mem_frontier G).mp hxF).2.2
      have hins : (insert x T)⊆C := insert_subset hxC hTC
      have hcard := card_insert_of_notMem hxT
      have hfc := frontier_insert_card hxF hyC hyT hyF e
      have hlt : C.card - (insert x T).card < n := by
        have hle := card_le_card hins
        omega
      obtain ⟨D,hDC,hDT,hD,hdD,hbound⟩ :=
        ih _ hlt _ rfl hins (conn_insert hT hM)
      exact ⟨D,hDC,(subset_insert _ _).trans hDT,hD,hdD,by omega⟩

theorem cd_from_frontier (hG : G.Connected) {S : Finset V}
    (hS : Conn G S) :
    ∃ D : Finset V, CD G D ∧ D.card + (frontier G univ S).card ≤ Fintype.card V := by
  obtain ⟨D,_,_,hc,hd,hcard⟩ := grow_core (whole_conn hG) (subset_univ S) hS
  exact ⟨D,⟨hc,fun x hx=>hd x (mem_univ _) hx⟩,by simpa using hcard⟩

def Outside (U : Finset V) : Finset V := univ \ U
@[simp] theorem mem_outside {U : Finset V} {x : V} : x∈Outside U ↔ x∉U := by
  simp [Outside]

theorem outside_card (U : Finset V) : (Outside U).card + U.card = Fintype.card V := by
  simpa [Outside] using card_sdiff_add_card_eq_card (subset_univ U)

theorem frontier_budget {U S A K : Finset V} (hA : A⊆Outside U)
    (hcover : Outside U \ A ⊆ frontier G univ S)
    (hKU : K⊆U) (hKF : K⊆frontier G univ S) :
    (Outside U).card - A.card + K.card ≤ (frontier G univ S).card := by
  have hdis : Disjoint (Outside U \ A) K := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_outside.mp (mem_sdiff.mp hx).1) (hKU hy)
  have h := card_le_card (union_subset hcover hKF)
  rw [card_union_of_disjoint hdis] at h
  have hsd := card_sdiff_add_card_eq_card hA
  omega

theorem cd_budget (hG : G.Connected) {U S A K : Finset V}
    (hS : Conn G S) (hA : A⊆Outside U)
    (hcover : Outside U \ A ⊆ frontier G univ S)
    (hKU : K⊆U) (hKF : K⊆frontier G univ S) (hsize : A.card ≤ K.card) :
    ∃ D, CD G D ∧ D.card ≤ U.card := by
  obtain ⟨D,hD,h⟩ := cd_from_frontier hG hS
  have hh := frontier_budget hA hcover hKU hKF
  have hu := outside_card U
  have hle := card_le_card hA
  exact ⟨D,hD,by omega⟩

end HubEq
