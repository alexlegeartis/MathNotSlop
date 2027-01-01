module
public import Frontier

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

noncomputable def component (U : Finset V) (x : V) : Finset V := by
  classical
  exact U.filter fun y => Reach G U x y
noncomputable def components (U : Finset V) : Finset (Finset V) :=
  U.image (component G U)

@[simp] theorem mem_component {U : Finset V} {x y : V} :
    y∈component G U x ↔ Reach G U x y := by
  classical
  simp only [component,mem_filter]
  exact ⟨fun h=>h.2, fun h=>⟨h.finish,h⟩⟩

variable {G}
theorem component_subset {U : Finset V} {x : V} : component G U x ⊆ U :=
  fun _ h => ((mem_component G).mp h).finish
theorem component_self {U : Finset V} {x : V} (hx : x∈U) : x∈component G U x :=
  (mem_component G).mpr (.refl hx)
theorem component_eq {U : Finset V} {x y : V} (h : Reach G U x y) :
    component G U x = component G U y := by
  ext z
  simp only [mem_component]
  exact ⟨fun hz=>h.symm.trans hz,fun hz=>h.trans hz⟩

theorem reach_component {U : Finset V} {x y : V} (h : Reach G U x y) :
    Reach G (component G U x) x y := by
  induction h with
  | refl hx => exact .refl (component_self hx)
  | tail h hw e ih => exact .tail ih ((mem_component G).mpr (.tail h hw e)) e

theorem component_conn {U : Finset V} {x : V} (hx : x∈U) :
    Conn G (component G U x) :=
  conn_of_root (component_self hx) (fun _ hy=>reach_component ((mem_component G).mp hy))

theorem component_mem_components {U : Finset V} {x : V} (hx : x∈U) :
    component G U x ∈ components G U :=
  mem_image.mpr ⟨x,hx,rfl⟩
theorem components_spec {U C : Finset V} (hC : C∈components G U) :
    C⊆U ∧ Conn G C ∧ ∀ x∈C, C=component G U x := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hC
  exact ⟨component_subset,component_conn hr,fun x hx=>component_eq ((mem_component G).mp hx)⟩
theorem components_disjoint {U C D : Finset V} (hC : C∈components G U)
    (hD : D∈components G U) (hne : C≠D) : Disjoint C D := by
  refine disjoint_left.mpr fun x hx hy=>?_ 
  exact hne ((components_spec hC).2.2 x hx |>.trans ((components_spec hD).2.2 x hy).symm)
theorem comp_closed {U C : Finset V} (hC : C∈components G U)
    {x y : V} (hx : x∈C) (hy : y∈U) (e : G.Adj x y) : y∈C := by
  rw [(components_spec hC).2.2 x hx]
  exact (mem_component G).mpr (Reach.edge ((components_spec hC).1 hx) hy e)

theorem comp_attach (hG : G.Connected) {U C : Finset V}
    (hC : C∈components G U) (hproper : Outside U ≠ ∅) :
    ∃ x∉U, Meets G x C := by
  classical
  obtain ⟨hsub,hconn,_⟩ := components_spec hC
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hproper
  obtain ⟨x,hx,y,_,hyC,e⟩ := conn_cross (whole_conn hG) (subset_univ C)
    hconn.1 ⟨v,mem_univ _,fun hvC => (mem_outside.mp hv) (hsub hvC)⟩
  have hyU : y∉U := fun h=>hyC (comp_closed hC hx h e)
  exact ⟨y,hyU,x,hx,e.symm⟩

noncomputable def contacts (G : SimpleGraph V) (U : Finset V) (v : V) : Finset (Finset V) := by
  classical
  exact (components G U).filter fun C => Meets G v C

@[simp] theorem mem_contacts {U C : Finset V} {v : V} :
    C∈contacts G U v ↔ C∈components G U ∧ Meets G v C := by
  classical
  simp [contacts]

theorem contacts_subset {U : Finset V} {v : V} : contacts G U v ⊆ components G U :=
  fun _ h => ((mem_contacts).mp h).1

theorem hub_pair {U : Finset V} (hH : Hub G U) {v w : V} (hv : v∉U) (hw : w∉U) :
    v=w ∨ G.Adj v w ∨ ∃ C∈contacts G U v, C∈contacts G U w := by
  rcases hH v hv w hw with h | h | ⟨x,hx,y,hy,ev,her,ew⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · let C := component G U x
    have hc : C∈components G U := component_mem_components hx
    exact Or.inr (Or.inr ⟨C,(mem_contacts).mpr ⟨hc,x,component_self hx,ev⟩,
      (mem_contacts).mpr ⟨hc,y,(mem_component G).mpr her,ew⟩⟩)

theorem contacts_cover_all (hG : G.Connected) {U : Finset V} (hproper : Outside U ≠ ∅)
    {C : Finset V} (hC : C∈components G U) :
    ∃ v∉U, C∈contacts G U v := by
  obtain ⟨v,hv,h⟩ := comp_attach hG hC hproper
  exact ⟨v,hv,(mem_contacts).mpr ⟨hC,h⟩⟩

/-- A star consists of one exterior anchor and whole components it meets. -/
noncomputable def star (v : V) (K : Finset (Finset V)) : Finset V :=
  insert v (K.biUnion id)

theorem mem_star {v x : V} {K : Finset (Finset V)} :
    x∈star v K ↔ x=v ∨ ∃ C∈K, x∈C := by
  simp [star]
theorem star_root (v : V) (K : Finset (Finset V)) : v∈star v K :=
  mem_star.mpr (Or.inl rfl)
theorem star_has {v : V} {K : Finset (Finset V)} {C : Finset V} (hC : C∈K) :
    C⊆star v K := fun _ h => mem_star.mpr (Or.inr ⟨C,hC,h⟩)

theorem star_conn {U : Finset V} {v : V} {K : Finset (Finset V)}
    (hK : K⊆contacts G U v) : Conn G (star v K) := by
  apply conn_of_root (star_root v K)
  intro x hx
  rcases mem_star.mp hx with rfl | ⟨C,hC,hxC⟩
  · exact .refl hx
  · obtain ⟨hc, a,ha,ea⟩ := (mem_contacts).mp (hK hC)
    exact (Reach.edge (star_root v K) (star_has hC ha) ea).trans
      (((components_spec hc).2.1.2 a ha x hxC).mono (star_has hC))

theorem star_subset {U : Finset V} {v : V} {K : Finset (Finset V)}
    (hK : K⊆components G U) : star v K ⊆ insert v U := by
  intro x hx
  rcases mem_star.mp hx with rfl | ⟨C,hC,hxC⟩
  · simp
  · exact mem_insert_of_mem ((components_spec (hK hC)).1 hxC)

noncomputable def baseStar (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  star v (contacts G U v)

theorem baseStar_conn {U : Finset V} {v : V} : Conn G (baseStar G U v) :=
  star_conn (subset_refl _)
theorem baseStar_subset {U : Finset V} {v : V} : baseStar G U v ⊆ insert v U :=
  star_subset contacts_subset

theorem baseStar_cover {U : Finset V} (hH : Hub G U) {v w : V}
    (hv : v∉U) (hw : w∉U) (hne : w≠v) : Meets G w (baseStar G U v) := by
  rcases hub_pair hH hv hw with h | h | ⟨C,hC,hD⟩
  · exact False.elim (hne h.symm)
  · exact ⟨v,star_root v _,h.symm⟩
  · exact meets_mono ((mem_contacts).mp hD).2 (star_has hC)

theorem missed_disjoint {U C : Finset V} {v : V} (hv : v∉U)
    (hC : C∈components G U) (hmiss : C∉contacts G U v) :
    Disjoint C (baseStar G U v) := by
  refine disjoint_left.mpr fun x hx hy=>?_
  rcases mem_star.mp hy with rfl | ⟨D,hD,hxD⟩
  · exact hv ((components_spec hC).1 hx)
  · have heq : C=D := by
      by_contra hne
      exact disjoint_left.mp (components_disjoint hC ((mem_contacts).mp hD).1 hne) hx hxD
    exact hmiss (heq.symm ▸ hD)

/-- Preserve outside domination when extending by vertices in U and designated anchors. -/
theorem cover_extend {U S T A : Finset V} (hSt : S⊆T) (hT : T⊆A∪U)
    (hcov : ∀ w∈Outside U \ A, Meets G w S) :
    Outside U \ A ⊆ frontier G univ T := by
  intro w hw
  obtain ⟨hwU,hwA⟩ := mem_sdiff.mp hw
  exact (mem_frontier G).mpr ⟨mem_univ _,fun h=>by
    rcases mem_union.mp (hT h) with h | h
    · exact hwA h
    · exact (mem_outside.mp hwU) h, meets_mono (hcov w hw) hSt⟩

theorem base_cover_front {U : Finset V} (hH : Hub G U) {v : V} (hv : v∉U) :
    Outside U \ {v} ⊆ frontier G univ (baseStar G U v) := by
  apply cover_extend (subset_refl _)
  · simpa [singleton_union] using (baseStar_subset (G:=G) (U:=U) (v:=v))
  · intro w hw
    obtain ⟨hwo,hn⟩ := mem_sdiff.mp hw
    exact baseStar_cover hH hv (mem_outside.mp hwo) (by simpa using hn)

end HubEq
