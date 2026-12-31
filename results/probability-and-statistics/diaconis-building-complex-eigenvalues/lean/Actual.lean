import FaceFamily

namespace DB
open Function Finset
noncomputable section

instance : Fintype ActualFlag := Fintype.ofEquiv State flagEquiv
local instance : DecidableEq ActualFlag := Classical.decEq _

theorem actual_flag_count : Fintype.card ActualFlag=315 := by
  rw [←Fintype.card_congr flagEquiv]
  simp

def actualSelected (c:Choice) : Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) (genSet (generators c))

theorem actual_selected_mask (c:Choice) : moduleMask (actualSelected c)=selected c := by
  unfold actualSelected
  rw [←selected_span c]
  exact moduleMask_maskModule (selected_valid c).2 (selected_valid c).1

def ActualResidue (c:Choice) (f:ActualFlag) : Prop :=
  f.L=actualSelected c ∨ f.P=actualSelected c ∨ f.H=actualSelected c

theorem residue_actual (c:Choice) (i:State) :
    residue c i↔ActualResidue c (flagEquiv i) := by
  change residue c i↔ActualResidue c (actualFlag i)
  unfold residue ActualResidue
  simp only [←moduleMask_inj.eq_iff,actual_L_mask,actual_P_mask,actual_H_mask,actual_selected_mask]

theorem adj_equiv (i j:State) : Adj i j↔AdjActual (flagEquiv i) (flagEquiv j) := adj_actual i j

theorem gallery_map {α β:Type} {adj:α→α→Prop} {adj':β→β→Prop}
    (f:α→β) (hf:∀x y,adj x y→adj' (f x) (f y)) {x y:α} {k:Nat}
    (g:Gallery adj x y k) : Gallery adj' (f x) (f y) k := by
  induction g with
  | nil => exact Gallery.nil _
  | cons hxy _ ih => exact Gallery.cons (hf _ _ hxy) ih

theorem gallery_equiv (i j:State) (k:Nat) :
    Gallery Adj i j k↔Gallery AdjActual (flagEquiv i) (flagEquiv j) k := by
  constructor
  · exact gallery_map flagEquiv (fun x y=>(adj_equiv x y).1)
  · intro h
    have hh:=gallery_map flagEquiv.symm (fun x y hx=> (adj_equiv (flagEquiv.symm x) (flagEquiv.symm y)).2 (by simpa using hx)) h
    simpa using hh

def actualProj (c:Choice) (f:ActualFlag) : ActualFlag := flagEquiv (fpr (flagEquiv.symm f) c)

theorem actual_nearest (c:Choice) :
    IsNearest AdjActual (ActualResidue c) (actualProj c) := by
  intro f
  let i:=flagEquiv.symm f
  have hfi:flagEquiv i=f:=flagEquiv.apply_symm_apply _
  obtain ⟨hr,k,hg,hmin,hu⟩:=selected_nearest c i
  have hp:actualProj c f=flagEquiv (fpr i c):=rfl
  refine ⟨by rw [hp]; exact (residue_actual c _).1 hr,k,?_,?_,?_⟩
  · rw [hp,←hfi]
    exact (gallery_equiv _ _ _).1 hg
  · intro y t hy hpath
    let j:=flagEquiv.symm y
    have hj:flagEquiv j=y:=flagEquiv.apply_symm_apply _
    rw [←hfi,←hj] at hpath
    rw [←hj] at hy
    exact hmin j t ((residue_actual c _).2 hy) ((gallery_equiv _ _ _).2 hpath)
  · intro y hy hpath
    let j:=flagEquiv.symm y
    have hj:flagEquiv j=y:=flagEquiv.apply_symm_apply _
    rw [←hfi,←hj] at hpath
    rw [←hj] at hy
    rw [←hj,hp]
    exact congrArg flagEquiv (hu j ((residue_actual c _).2 hy) ((gallery_equiv _ _ _).2 hpath))

/-- The transition matrix on literal full flags, rather than encoded
states. The four summands are the four actual vertex projections. -/
def actualMatrix (f g:ActualFlag) : ℝ := chosenMatrix (flagEquiv.symm f) (flagEquiv.symm g)

theorem actual_matrix_definition (f g:ActualFlag) :
    actualMatrix f g=(∑c:Choice,if actualProj c f=g then (1:ℝ) else 0)/4 := by
  classical
  unfold actualMatrix chosenMatrix
  congr 1
  apply sum_congr rfl
  intro c hc
  have he: fpr (flagEquiv.symm f) c=flagEquiv.symm g ↔ actualProj c f=g:=by
    constructor
    · intro h
      unfold actualProj
      rw [h,Equiv.apply_symm_apply]
    · intro h
      unfold actualProj at h
      have hh:=congrArg flagEquiv.symm h
      simpa using hh
  exact if_congr he rfl rfl

/-- Reindexing preserves stochasticity and eigenvectors. -/
theorem actual_row_stochastic (A:State→State→ℝ) (h:RowStochastic A) :
    RowStochastic (fun f g:ActualFlag=>A (flagEquiv.symm f) (flagEquiv.symm g)) := by
  constructor
  · intro i j
    exact h.1 _ _
  · intro i
    rw [Equiv.sum_comp flagEquiv.symm (A (flagEquiv.symm i))]
    exact h.2 _

theorem actual_nonreal (A:State→State→ℝ) (h:HasNonrealEigen A) :
    HasNonrealEigen (fun f g:ActualFlag=>A (flagEquiv.symm f) (flagEquiv.symm g)) := by
  obtain ⟨z,hzi,g,hg,he⟩:=h
  refine ⟨z,hzi,g∘flagEquiv.symm,?_,?_⟩
  · intro hc
    apply hg
    funext j
    have hh:=congrFun hc (flagEquiv j)
    simpa [Function.comp] using hh
  · intro i
    change (∑j:ActualFlag,(A (flagEquiv.symm i) (flagEquiv.symm j):ℂ)*g (flagEquiv.symm j))=z*g (flagEquiv.symm i)
    rw [Equiv.sum_comp flagEquiv.symm (fun j=>(A (flagEquiv.symm i) j:ℂ)*g j)]
    exact he _

/-- Literal unconditional primary result of the paper. -/
theorem diaconis_example :
    (∀ c,IsNearest AdjActual (ActualResidue c) (actualProj c)) ∧
    RowStochastic actualMatrix ∧ HasNonrealEigen actualMatrix :=
  ⟨actual_nearest,actual_row_stochastic _ chosen_stochastic,actual_nonreal _ chosen_nonreal⟩

end
end DB
