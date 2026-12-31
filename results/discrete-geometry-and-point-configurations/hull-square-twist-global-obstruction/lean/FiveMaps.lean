import FoldModel

namespace SquareTwist

abbrev A : Face := 6
abbrev B : Face := 11
abbrev R : Face := 14
abbrev D : Face := 15
abbrev C : Face := 16
abbrev eAB : CreaseID := 14
abbrev eBR : CreaseID := 19
abbrev eRD : CreaseID := 22
abbrev eDC : CreaseID := 24

lemma adjAB : Adj eAB A B := by decide
lemma adjBR : Adj eBR B R := by decide
lemma adjRD : Adj eRD R D := by decide
lemma adjDC : Adj eDC D C := by decide
lemma mountainAB : (crease eAB).full.mv=MV.M := by decide
lemma mountainDC : (crease eDC).full.mv=MV.M := by decide

/-- The four reflections in x+y=14, x=9, x=11, y=x−6. -/
def reflAB : Affine := ⟨0,-1,-1,0,14,14⟩
def reflBR : Affine := ⟨-1,0,0,1,18,0⟩
def reflRD : Affine := ⟨-1,0,0,1,22,0⟩
def reflDC : Affine := ⟨0,1,1,0,6,-6⟩

lemma rigid_reflAB : Rigid reflAB := by intro a b p; norm_num [dotDiff,Affine.eval,reflAB]; ring
lemma rigid_reflBR : Rigid reflBR := by intro a b p; norm_num [dotDiff,Affine.eval,reflBR]; ring
lemma rigid_reflRD : Rigid reflRD := by intro a b p; norm_num [dotDiff,Affine.eval,reflRD]; ring
lemma rigid_reflDC : Rigid reflDC := by intro a b p; norm_num [dotDiff,Affine.eval,reflDC]; ring

lemma det_reflAB : reflAB.det= -1 := by norm_num [Affine.det,reflAB]
lemma det_reflBR : reflBR.det= -1 := by norm_num [Affine.det,reflBR]
lemma det_reflRD : reflRD.det= -1 := by norm_num [Affine.det,reflRD]
lemma det_reflDC : reflDC.det= -1 := by norm_num [Affine.det,reflDC]

lemma reflAB_fix_a : reflAB.eval (rp (crease eAB).full.edge.a)=rp (crease eAB).full.edge.a := by
  change reflAB.eval (rp (5,9))=rp (5,9); norm_num [reflAB,Affine.eval,rp]
lemma reflAB_fix_b : reflAB.eval (rp (crease eAB).full.edge.b)=rp (crease eAB).full.edge.b := by
  change reflAB.eval (rp (9,5))=rp (9,5); norm_num [reflAB,Affine.eval,rp]
lemma reflBR_fix_a : reflBR.eval (rp (crease eBR).full.edge.a)=rp (crease eBR).full.edge.a := by
  change reflBR.eval (rp (9,5))=rp (9,5); norm_num [reflBR,Affine.eval,rp]
lemma reflBR_fix_b : reflBR.eval (rp (crease eBR).full.edge.b)=rp (crease eBR).full.edge.b := by
  change reflBR.eval (rp (9,15))=rp (9,15); norm_num [reflBR,Affine.eval,rp]
lemma reflRD_fix_a : reflRD.eval (rp (crease eRD).full.edge.a)=rp (crease eRD).full.edge.a := by
  change reflRD.eval (rp (11,5))=rp (11,5); norm_num [reflRD,Affine.eval,rp]
lemma reflRD_fix_b : reflRD.eval (rp (crease eRD).full.edge.b)=rp (crease eRD).full.edge.b := by
  change reflRD.eval (rp (11,15))=rp (11,15); norm_num [reflRD,Affine.eval,rp]
lemma reflDC_fix_a : reflDC.eval (rp (crease eDC).full.edge.a)=rp (crease eDC).full.edge.a := by
  change reflDC.eval (rp (11,5))=rp (11,5); norm_num [reflDC,Affine.eval,rp]
lemma reflDC_fix_b : reflDC.eval (rp (crease eDC).full.edge.b)=rp (crease eDC).full.edge.b := by
  change reflDC.eval (rp (15,9))=rp (15,9); norm_num [reflDC,Affine.eval,rp]

lemma crease_end_ne (e : CreaseID) : rp (crease e).full.edge.a≠rp (crease e).full.edge.b := by
  have h : (crease e).full.edge.a≠(crease e).full.edge.b := by fin_cases e <;> decide
  exact fun he=>h (rp_injective he)

lemma NecessaryFold.step (F : NecessaryFold) {e u v} (h : Adj e u v) (r : Affine) (hr : Rigid r)
    (ha : r.eval (rp (crease e).full.edge.a)=rp (crease e).full.edge.a)
    (hb : r.eval (rp (crease e).full.edge.b)=rp (crease e).full.edge.b) (hd : r.det= -1) :
    ∀ p : P, (F.maps v).eval p=(F.maps u).eval (r.eval p) :=
  forced_reflection (F.rigid u) (F.rigid v) hr (crease_end_ne e)
    (F.agree_a e u v h) (F.agree_b e u v h) (F.opposite e u v h) ha hb hd

/-- The five prospective planar maps, in the coordinates fixing A; other faces
are not needed, and tableMap is not asserted to be their full folding. -/
def mapB : Affine := ⟨0,-1,-1,0,14,14⟩
def mapR : Affine := ⟨0,-1,1,0,14,-4⟩
def mapD : Affine := ⟨0,-1,-1,0,14,18⟩
def mapC : Affine := ⟨-1,0,0,-1,20,12⟩
def tableMap (f : Face) : Affine := if f=B then mapB else if f=R then mapR else if f=D then mapD else if f=C then mapC else Affine.id

lemma table_A : tableMap A=Affine.id := by rfl
lemma table_B : tableMap B=mapB := by rfl
lemma table_R : tableMap R=mapR := by rfl
lemma table_D : tableMap D=mapD := by rfl
lemma table_C : tableMap C=mapC := by rfl

lemma mapB_eq (p : P) : mapB.eval p=reflAB.eval p := rfl
lemma mapR_eq (p : P) : mapR.eval p=mapB.eval (reflBR.eval p) := by
  apply Prod.ext <;> norm_num [Affine.eval,mapR,mapB,reflBR] <;> ring
lemma mapD_eq (p : P) : mapD.eval p=mapR.eval (reflRD.eval p) := by
  apply Prod.ext <;> norm_num [Affine.eval,mapD,mapR,reflRD] <;> ring
lemma mapC_eq (p : P) : mapC.eval p=mapD.eval (reflDC.eval p) := by
  apply Prod.ext <;> norm_num [Affine.eval,mapC,mapD,reflDC] <;> ring

lemma forced_B (F : NecessaryFold) (p : P) : (F.maps B).eval p=(F.maps A).eval (mapB.eval p) := by
  rw [mapB_eq]; exact F.step adjAB reflAB rigid_reflAB reflAB_fix_a reflAB_fix_b det_reflAB p
lemma forced_R (F : NecessaryFold) (p : P) : (F.maps R).eval p=(F.maps A).eval (mapR.eval p) := by
  rw [mapR_eq,←forced_B F]
  exact F.step adjBR reflBR rigid_reflBR reflBR_fix_a reflBR_fix_b det_reflBR p
lemma forced_D (F : NecessaryFold) (p : P) : (F.maps D).eval p=(F.maps A).eval (mapD.eval p) := by
  rw [mapD_eq,←forced_R F]
  exact F.step adjRD reflRD rigid_reflRD reflRD_fix_a reflRD_fix_b det_reflRD p
lemma forced_C (F : NecessaryFold) (p : P) : (F.maps C).eval p=(F.maps A).eval (mapC.eval p) := by
  rw [mapC_eq,←forced_D F]
  exact F.step adjDC reflDC rigid_reflDC reflDC_fix_a reflDC_fix_b det_reflDC p

def IsFive (f : Face) : Prop := f=A ∨ f=B ∨ f=R ∨ f=D ∨ f=C
instance instIsFiveDec (f : Face) : Decidable (IsFive f) := by unfold IsFive; infer_instance

/-- No normalization of the hypothetical global map is assumed: all five maps
are forced up to its arbitrary rigid initial map of A. -/
theorem forced_table (F : NecessaryFold) {f : Face} (hf : IsFive f) (p : P) :
    (F.maps f).eval p=(F.maps A).eval ((tableMap f).eval p) := by
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · rw [table_A,Affine.eval_id]
  · rw [table_B]; exact forced_B F p
  · rw [table_R]; exact forced_R F p
  · rw [table_D]; exact forced_D F p
  · rw [table_C]; exact forced_C F p

lemma same_diamond_orientation (F : NecessaryFold) : (F.maps C).det=(F.maps A).det := by
  rw [F.opposite eDC D C adjDC,F.opposite eRD R D adjRD,F.opposite eBR B R adjBR,F.opposite eAB A B adjAB]
  ring
lemma same_pleat_orientation (F : NecessaryFold) : (F.maps B).det=(F.maps D).det := by
  rw [F.opposite eRD R D adjRD,F.opposite eBR B R adjBR]; ring

/-- The original Table 1 polygon vertices (in its own cyclic order). -/
def tableFaces : Fin 5 → Face := ![A,B,R,D,C]
def origVertices : Fin 5 → Quad := ![
  ![(9,5),(5,9),(1,5),(5,1)], ![(5,9),(9,5),(9,15),(5,11)],
  ![(9,5),(11,5),(11,15),(9,15)], ![(11,5),(15,9),(15,11),(11,15)],
  ![(19,5),(15,9),(11,5),(15,1)]]
def foldedVertices : Fin 5 → Quad := ![
  ![(9,5),(5,9),(1,5),(5,1)], ![(5,9),(9,5),(-1,5),(3,9)],
  ![(9,5),(9,7),(-1,7),(-1,5)], ![(9,7),(5,3),(3,3),(-1,7)],
  ![(1,7),(5,3),(9,7),(5,11)]]
def tableShift : Fin 5 → Fin 4 := ![2,1,1,1,2]

theorem table_original_exact (k : Fin 5) : ∀ i : Fin 4,
    faceQuad (tableFaces k) (i+tableShift k)=origVertices k i := by fin_cases k <;> decide

theorem table_folded_exact (k : Fin 5) (i : Fin 4) :
    (tableMap (tableFaces k)).eval (rp (origVertices k i))=rp (foldedVertices k i) := by
  fin_cases k <;> fin_cases i <;> norm_num [tableFaces,origVertices,foldedVertices,table_A,table_B,table_R,table_D,table_C,Affine.eval,mapB,mapR,mapD,mapC,Affine.id,rp]

end SquareTwist
