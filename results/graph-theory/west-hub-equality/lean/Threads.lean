module
public import Line

@[expose] public section
open Finset
namespace HubEq
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

theorem hard_component_thin (hG : G.Connected) {U C : Finset V} (h : Hard G U)
    (hr : 2≤(components G U).card) (hC : C∈components G U)
    {r : V} (hrC : r∈C) (hAttach : ∃ w∉C, G.Adj r w) :
    Thin G C r := by
  classical
  obtain ⟨w,hwC,e⟩ := hAttach
  have hw : w∉U := fun hwU=>hwC (comp_closed hC hrC hwU e)
  obtain ⟨v,hv,hmiss⟩ := hard_no_universal hG h hr hC
  have hvw : w≠v := fun he => hmiss ((mem_contacts).mpr ⟨hC,r,hrC,he ▸ e.symm⟩)
  intro T hTC hT hrT
  by_contra! hh
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hh
  obtain ⟨haC,haT,haM⟩ := (mem_frontier G).mp ha
  obtain ⟨hbC,hbT,hbM⟩ := (mem_frontier G).mp hb
  let S := basePlus G U v w ∪ T
  have hS : Conn G S := conn_union_adj (basePlus_conn h.1 hv hw hvw) hT
    (by simp [basePlus]) hrT e.symm
  have hs : S⊆{v,w}∪U := union_subset basePlus_subset (hTC.trans ((components_spec hC).1.trans subset_union_right))
  have hcover := pair_cover_extend h.1 (v:=v) (w:=w) hv ((subset_insert _ _).trans subset_union_left) hs
  have haU := (components_spec hC).1 haC
  have hbU := (components_spec hC).1 hbC
  have hKU : ({a,b}:Finset V)⊆U := insert_subset haU (singleton_subset_iff.mpr hbU)
  have haS : a∉S := by
    simp [S,missed_not_basePlus hv hw hC hmiss haC,haT]
  have hbS : b∉S := by
    simp [S,missed_not_basePlus hv hw hC hmiss hbC,hbT]
  have haF : a∈frontier G univ S := (mem_frontier G).mpr ⟨mem_univ _,haS,meets_mono haM subset_union_right⟩
  have hbF : b∈frontier G univ S := (mem_frontier G).mpr ⟨mem_univ _,hbS,meets_mono hbM subset_union_right⟩
  have hKF : ({a,b}:Finset V)⊆frontier G univ S := insert_subset haF (singleton_subset_iff.mpr hbF)
  obtain ⟨D,hD,hDC⟩ := cd_budget hG hS (pair_outside hv hw) hcover hKU hKF (by simp [hvw.symm,hab])
  exact (not_lt_of_ge hDC) (h.2 D hD)

theorem hard_component_thread (hG : G.Connected) {U C : Finset V} (h : Hard G U)
    (hr : 2≤(components G U).card) (hC : C∈components G U) : Thread G C := by
  apply thread_of_attachment_thin (components_spec hC).2.1
  · obtain ⟨w,hw,r,hr,e⟩ := comp_attach hG hC (hard_proper hG h)
    exact ⟨r,hr,w,fun h=>hw ((components_spec hC).1 h),e.symm⟩
  · exact fun r hrC ha => hard_component_thin hG h hr hC hrC ha

theorem undominated_adj {W : Finset V} (hH : Hub G W)
    {y x : V} (hy : y∉W) (hyM : ¬Meets G y W) (hx : x∉W) (hne : x≠y) :
    G.Adj y x := by
  rcases hH y hy x hx with he|he|⟨a,ha,b,hb,e1,_,_⟩
  · exact False.elim (hne he.symm)
  · exact he
  · exact False.elim (hyM ⟨a,ha,e1⟩)

theorem hard_connected_thread (hG : G.Connected) {W : Finset V} (h : Hard G W)
    (hW : Conn G W) : Thread G W := by
  classical
  have hd : ¬ Dominates G W := fun hd => (lt_irrefl _) (h.2 W ⟨hW,hd⟩)
  obtain ⟨y,hy,hyM⟩ : ∃ y∉W, ¬ Meets G y W := by
    unfold Dominates at hd; push_neg at hd; exact hd
  apply thread_of_attachment_thin hW
  · obtain ⟨a,ha,b,hb,hbW,e⟩ := conn_cross (whole_conn hG) (subset_univ W) hW.1
      ⟨y,mem_univ _,hy⟩
    exact ⟨a,ha,b,hbW,e⟩
  · intro r hr hrM
    obtain ⟨x,hx,e⟩ := hrM
    have hxy : x≠y := fun e' => hyM ⟨r,hr,e' ▸ e.symm⟩
    intro T hTW hT hrT
    by_contra! hh
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hh
    obtain ⟨haW,haT,haM⟩ := (mem_frontier G).mp ha
    obtain ⟨hbW,hbT,hbM⟩ := (mem_frontier G).mp hb
    let A : Finset V := {x,y}
    let S := A ∪ T
    have eYX := undominated_adj h.1 hy hyM hx hxy
    have hA : Conn G A := conn_insert (conn_singleton y) ⟨y,by simp,eYX.symm⟩
    have hS : Conn G S := conn_union_adj hA hT (by simp [A]) hrT e.symm
    have hcover : Outside W \ A ⊆ frontier G univ S := by
      intro z hz
      obtain ⟨hzW,hzA⟩ := mem_sdiff.mp hz
      have hzy : z≠y := fun he=>hzA (by simp [A,he])
      have hzW' := mem_outside.mp hzW
      have hzS : z∉S := by
        intro hmem
        rcases mem_union.mp hmem with he|he
        · exact hzA he
        · exact hzW' (hTW he)
      exact (mem_frontier G).mpr ⟨mem_univ _,hzS,y,by simp [S,A],
        (undominated_adj h.1 hy hyM hzW' hzy).symm⟩
    have haA : a∉A := by
      intro hmem
      exact (mem_outside.mp (pair_outside hx hy hmem)) haW
    have hbA : b∉A := by
      intro hmem
      exact (mem_outside.mp (pair_outside hx hy hmem)) hbW
    have haF : a∈frontier G univ S := (mem_frontier G).mpr ⟨mem_univ _,by simp [S,haA,haT],
      meets_mono haM subset_union_right⟩
    have hbF : b∈frontier G univ S := (mem_frontier G).mpr ⟨mem_univ _,by simp [S,hbA,hbT],
      meets_mono hbM subset_union_right⟩
    obtain ⟨D,hD,hDC⟩ := cd_budget hG hS (pair_outside hx hy) hcover
      (insert_subset haW (singleton_subset_iff.mpr hbW)) (insert_subset haF (singleton_subset_iff.mpr hbF)) (by simp [hxy,hab])
    exact (not_lt_of_ge hDC) (h.2 D hD)

end HubEq
