import LooseSupport

namespace OSP.Erdos827
noncomputable section
variable {V : Type*} [DecidableEq V]
abbrev Edges (V : Type*) := Finset (Finset V)
variable {E : Edges V} {A B C D : Finset V}

def Link (A B : Finset V) (x : V) := x ∈ A ∧ x ∈ B
def Linear (E : Edges V) := ∀ ⦃A B : Finset V⦄, A ∈ E → B ∈ E → A ≠ B → (A∩B).card≤1

theorem unique_link (hle : (A∩B).card≤1) {x z : V} (hx : Link A B x) (hz : Link A B z) : z=x := by
  by_contra ne
  have hsub : ({z,x} : Finset V) ⊆ A∩B := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact Finset.mem_inter.mpr hz
    · rw [Finset.mem_singleton] at ht
      subst t
      exact Finset.mem_inter.mpr hx
  have h := Finset.card_le_card hsub
  simp [ne] at h
  omega

theorem inter_eq_of_link (hle : (A∩B).card≤1) {x : V} (hx : Link A B x) : A∩B={x} := by
  ext z
  simp only [Finset.mem_singleton]
  exact ⟨fun hz => unique_link hle hx (Finset.mem_inter.mp hz),
    fun h => h ▸ Finset.mem_inter.mpr hx⟩

def HasTri (E : Edges V) := ∃ (A B C : Finset V) (x y z : V),
  A ∈ E ∧ B ∈ E ∧ C ∈ E ∧ A ≠ B ∧ B ≠ C ∧ C ≠ A ∧
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ Link A B x ∧ Link B C y ∧ Link C A z

def HasQuad (E : Edges V) := ∃ (A B C D : Finset V) (x y z w : V),
  A ∈ E ∧ B ∈ E ∧ C ∈ E ∧ D ∈ E ∧ A ≠ B ∧ A ≠ C ∧ A ≠ D ∧
  B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ x ≠ y ∧ x ≠ z ∧ x ≠ w ∧
  y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ Link A B x ∧ Link B C y ∧ Link C D z ∧ Link D A w

theorem chord_empty (lin : Linear E) (noTri : ¬HasTri E)
    {x y z w : V} (hA : A ∈ E) (hB : B ∈ E) (hC : C ∈ E) (hD : D ∈ E)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hCD : C ≠ D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hzw : z ≠ w) (hx : Link A B x) (hy : Link B C y)
    (hz : Link C D z) (hw : Link D A w) :
    A∩C=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hta,htc⟩ := Finset.mem_inter.mp ht
  by_cases htx : t=x
  · subst t
    exact noTri ⟨C,D,A,z,w,x,hC,hD,hA,hCD,hAD.symm,hAC,hzw,hxw.symm,hxz,hz,hw,hta,htc⟩
  by_cases hty : t=y
  · subst t
    exact hxy.symm (unique_link (lin hA hB hAB) hx ⟨hta,hy.1⟩)
  exact noTri ⟨A,B,C,x,y,t,hA,hB,hC,hAB,hBC,hAC.symm,hxy,Ne.symm hty,htx,hx,hy,htc,hta⟩

theorem adjacent_mem {x : V} (hb : B ∈ E) (hx : Link A B x) : B ∈ adjacentCandidates E A := by
  exact Finset.mem_biUnion.mpr ⟨x,hx.1,Finset.mem_filter.mpr ⟨hb,by simpa using hx.2⟩⟩

theorem close_mem {z w : V} (hd : D ∈ E) (h : z ≠ w)
    (hz : Link A D z) (hw : Link C D w) : D ∈ closeCandidates E A C := by
  refine Finset.mem_biUnion.mpr ⟨(z,w),Finset.mem_product.mpr ⟨hz.1,hw.1⟩,?_⟩
  simp only [if_neg h]
  exact Finset.mem_filter.mpr ⟨hd,by intro i hi; rcases Finset.mem_insert.mp hi with rfl|hi; exact hz.2; simpa using (Finset.mem_singleton.mp hi) ▸ hw.2⟩

def triSupports (E : Edges V) : Edges V :=
  ((close3 E).image fun p => p.1.1∪p.1.2∪p.2).filter fun S => S.card=15

def quadSupports (E : Edges V) : Edges V :=
  ((close4 E).image fun p => p.1.1.1∪p.1.1.2∪p.1.2∪p.2).filter fun S => S.card=20

theorem tri_registered {F : Edges V} {U : Finset V} (hFE : F ⊆ E)
    (hFU : ∀ A ∈ F, A ⊆ U) (lin : Linear F) (sz : ∀ A ∈ E, (A : Finset V).card=6)
    (h : HasTri F) : ∃ S ∈ triSupports E, S ⊆ U := by
  obtain ⟨A,B,C,x,y,z,hA,hB,hC,hAB,hBC,hCA,_hxy,hyz,_hzx,hx,hy,hz⟩ := h
  refine ⟨A∪B∪C,Finset.mem_filter.mpr ⟨?_,?_⟩,Finset.union_subset (Finset.union_subset (hFU A hA) (hFU B hB)) (hFU C hC)⟩
  · apply Finset.mem_image.mpr
    refine ⟨((A,B),C),mem_extend.mpr ⟨mem_extend.mpr ⟨hFE hA,adjacent_mem (hFE hB) hx⟩,?_⟩,rfl⟩
    exact close_mem (hFE hC) hyz.symm ⟨hz.2,hz.1⟩ hy
  · exact loose3_card A B C x y z (sz A (hFE hA)) (sz B (hFE hB)) (sz C (hFE hC))
      (inter_eq_of_link (lin hA hB hAB) hx) (inter_eq_of_link (lin hB hC hBC) hy)
      (inter_eq_of_link (lin hC hA hCA) hz) hyz

theorem quad_registered {F : Edges V} {U : Finset V} (hFE : F ⊆ E)
    (hFU : ∀ A ∈ F, A ⊆ U) (lin : Linear F) (noTri : ¬HasTri F)
    (sz : ∀ A ∈ E, (A : Finset V).card=6) (h : HasQuad F) :
    ∃ S ∈ quadSupports E, S ⊆ U := by
  obtain ⟨A,B,C,D,x,y,z,w,hA,hB,hC,hD,hAB,hAC,hAD,hBC,hBD,hCD,hxy,hxz,hxw,
    hyz,hyw,hzw,hx,hy,hz,hw⟩ := h
  have hac := chord_empty lin noTri hA hB hC hD hAB hAC hAD hBC hCD hxy hxz hxw hzw hx hy hz hw
  have hbd := chord_empty lin noTri hB hC hD hA hBC hBD hAB.symm hCD hAD.symm
    hyz hyw hxy.symm hxw.symm hy hz hw hx
  refine ⟨A∪B∪C∪D,Finset.mem_filter.mpr ⟨?_,?_⟩,Finset.union_subset (Finset.union_subset (Finset.union_subset (hFU A hA) (hFU B hB)) (hFU C hC)) (hFU D hD)⟩
  · apply Finset.mem_image.mpr
    refine ⟨(((A,B),C),D),mem_extend.mpr ⟨mem_extend.mpr ⟨mem_extend.mpr
      ⟨hFE hA,adjacent_mem (hFE hB) hx⟩,adjacent_mem (hFE hC) hy⟩,?_⟩,rfl⟩
    exact close_mem (hFE hD) hzw.symm ⟨hw.2,hw.1⟩ hz
  · exact loose4_card A B C D x y z w (sz A (hFE hA)) (sz B (hFE hB)) (sz C (hFE hC)) (sz D (hFE hD))
      (inter_eq_of_link (lin hA hB hAB) hx) (inter_eq_of_link (lin hB hC hBC) hy)
      (inter_eq_of_link (lin hC hD hCD) hz) (inter_eq_of_link (lin hD hA hAD.symm) hw)
      hac hbd hzw.symm

#print axioms tri_registered
#print axioms quad_registered
end
end OSP.Erdos827
