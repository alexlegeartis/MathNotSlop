import Actual

namespace DB
open Function Finset
noncomputable section

def ActualFaceResidue (F:Face) (f:ActualFlag) : Prop :=
  ∀ m∈F.val,moduleMask f.L=m.val ∨ moduleMask f.P=m.val ∨ moduleMask f.H=m.val

theorem face_residue_actual (F:Face) (i:State) :
    FaceResidue F i↔ActualFaceResidue F (flagEquiv i) := by
  change FaceResidue F i↔ActualFaceResidue F (actualFlag i)
  simp [FaceResidue,ActualFaceResidue,containsMask,actual_L_mask,actual_P_mask,actual_H_mask]

def reindexProj (p:State→State) (f:ActualFlag) : ActualFlag := flagEquiv (p (flagEquiv.symm f))

theorem face_nearest_actual (F:Face) (p:State→State) (h: IsNearest Adj (FaceResidue F) p) :
    IsNearest AdjActual (ActualFaceResidue F) (reindexProj p) := by
  intro f
  let i:=flagEquiv.symm f
  have hfi:flagEquiv i=f:=flagEquiv.apply_symm_apply _
  obtain ⟨hr,k,hg,hmin,hu⟩:=h i
  have hp:reindexProj p f=flagEquiv (p i):=rfl
  refine ⟨by rw [hp]; exact (face_residue_actual F _).1 hr,k,?_,?_,?_⟩
  · rw [hp,←hfi]
    exact (gallery_equiv _ _ _).1 hg
  · intro y t hy hpath
    let j:=flagEquiv.symm y
    have hj:flagEquiv j=y:=flagEquiv.apply_symm_apply _
    rw [←hfi,←hj] at hpath
    rw [←hj] at hy
    exact hmin j t ((face_residue_actual F _).2 hy) ((gallery_equiv _ _ _).2 hpath)
  · intro y hy hpath
    let j:=flagEquiv.symm y
    have hj:flagEquiv j=y:=flagEquiv.apply_symm_apply _
    rw [←hfi,←hj] at hpath
    rw [←hj] at hy
    rw [←hj,hp]
    exact congrArg flagEquiv (hu j ((face_residue_actual F _).2 hy) ((gallery_equiv _ _ _).2 hpath))

local instance : DecidableEq ActualFlag := Classical.decEq _

def actualFamilyMatrix {α:Type} [Fintype α] (p:α→ActualFlag→ActualFlag) (w:α→ℝ) (i j:ActualFlag) : ℝ :=
  ∑F,w F*(if p F i=j then 1 else 0)

theorem reindex_family_matrix {α:Type} [Fintype α] (p:α→State→State) (w:α→ℝ) :
    actualFamilyMatrix (fun F=>reindexProj (p F)) w=
      (fun i j:ActualFlag=>familyMatrix p w (flagEquiv.symm i) (flagEquiv.symm j)) := by
  classical
  funext i j
  unfold actualFamilyMatrix familyMatrix
  apply sum_congr rfl
  intro F hF
  have he: reindexProj (p F) i=j ↔ p F (flagEquiv.symm i)=flagEquiv.symm j:=by
    constructor
    · intro h
      unfold reindexProj at h
      have hh:=congrArg flagEquiv.symm h
      simpa using hh
    · intro h
      unfold reindexProj
      rw [h,Equiv.apply_symm_apply]
  rw [if_congr he rfl rfl]

/-- Literal full-flag positive-probability companion for any
finite admissible family containing the selected four vertices. -/
theorem actual_family_positive {α:Type} [Fintype α] [Nonempty α]
    (embed:α→Face) (sel:Choice→α) (hs:∀c,embed (sel c)=selectedFace c)
    (hP:AllFaceProjections) (hS:SpectralOpenness) :
    ∃ (p:α→ActualFlag→ActualFlag) (w:α→ℝ),
      (∀F,IsNearest AdjActual (ActualFaceResidue (embed F)) (p F)) ∧ (∀F,0<w F) ∧ (∑F,w F=1) ∧
      RowStochastic (actualFamilyMatrix p w) ∧ HasNonrealEigen (actualFamilyMatrix p w) := by
  obtain ⟨p,w,hp,hw,hws,hst,hei⟩:=family_positive embed sel hs hP hS
  refine ⟨fun F=>reindexProj (p F),w,fun F=>face_nearest_actual _ _ (hp F),hw,hws,?_,?_⟩
  · rw [reindex_family_matrix]
    exact actual_row_stochastic _ hst
  · rw [reindex_family_matrix]
    exact actual_nonreal _ hei

theorem actual_all_positive (hP:AllFaceProjections) (hS:SpectralOpenness) :
    ∃ (p:Face→ActualFlag→ActualFlag) (w:Face→ℝ),
      (∀F,IsNearest AdjActual (ActualFaceResidue F) (p F)) ∧ (∀F,0<w F) ∧ (∑F,w F=1) ∧
      RowStochastic (actualFamilyMatrix p w) ∧ HasNonrealEigen (actualFamilyMatrix p w) :=
  actual_family_positive (α:=Face) id selectedFace (fun _=>rfl) hP hS

theorem actual_proper_positive (hP:AllFaceProjections) (hS:SpectralOpenness) :
    ∃ (p:ProperFace→ActualFlag→ActualFlag) (w:ProperFace→ℝ),
      (∀F,IsNearest AdjActual (ActualFaceResidue F.val) (p F)) ∧ (∀F,0<w F) ∧ (∑F,w F=1) ∧
      RowStochastic (actualFamilyMatrix p w) ∧ HasNonrealEigen (actualFamilyMatrix p w) :=
  actual_family_positive (α:=ProperFace) Subtype.val selectedProper (fun _=>rfl) hP hS

end
end DB
