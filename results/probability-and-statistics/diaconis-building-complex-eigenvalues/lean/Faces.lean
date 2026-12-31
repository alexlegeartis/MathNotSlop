import Eigen

namespace DB
open Function Finset
noncomputable section
set_option maxHeartbeats 0

def containsMask (i:State) (m:Fin 65536) : Prop :=
  (flag i).l=m.val ∨ (flag i).p=m.val ∨ (flag i).h=m.val

/-- All faces, i.e. subflags of full flags (including the empty subflag).
The checked bijection between masks and actual subspaces identifies
these exactly with the faces of the standard flag building. -/
def Face := {s:Finset (Fin 65536) // ∃ i:State, ∀ m∈s, containsMask i m}

instance : Finite Face := Subtype.finite
instance : Fintype Face := Fintype.ofFinite _
instance : Nonempty Face := ⟨⟨∅,⟨0,by simp⟩⟩⟩

def FaceResidue (F:Face) (i:State) : Prop := ∀ m∈F.val,containsMask i m

/-- Classical building projection theorem: AB08 Prop. 5.34.
Only needed for the unselected faces in the strict-positivity companion;
the selected maps were independently verified by finite galleries. -/
def AllFaceProjections : Prop :=
  ∀ F:Face, ∃ p:State→State, IsNearest Adj (FaceResidue F) p

def selMask (c:Choice) : Fin 65536 := ⟨selected c,(selected_valid c).2⟩

def selectedFace (c:Choice) : Face :=
  ⟨{selMask c},⟨fpr 0 c,by
    intro m hm
    have hg:m=selMask c:=mem_singleton.mp hm
    subst m
    exact (selected_nearest c 0).1⟩⟩

theorem selectedFace_residue (c:Choice) : FaceResidue (selectedFace c)=residue c := by
  funext i
  apply propext
  simp only [FaceResidue,selectedFace,mem_singleton,forall_eq]
  rfl

theorem selectedFace_projection (p:Face→State→State)
    (hp:∀F,IsNearest Adj (FaceResidue F) (p F)) (c:Choice) :
    p (selectedFace c)=fun i=>fpr i c := by
  apply nearest_unique (R:=residue c)
  · simpa only [selectedFace_residue] using hp (selectedFace c)
  · exact selected_nearest c

theorem entry_le_one {ι:Type*} [Fintype ι] {A:ι→ι→ℝ} (h:RowStochastic A) (i j:ι) :
    A i j≤1 := by
  classical
  calc
    A i j≤∑k,A i k:=single_le_sum (f:=fun k=>A i k) (fun k _=>h.1 i k) (mem_univ j)
    _=1:=h.2 i

/-- Standard spectral continuity for every real square matrix,
an open condition on its entries. See the Crosswalk for the
classical continuity-of-roots/Rouché theorem application. -/
def SpectralOpenness : Prop :=
  ∀ (n:ℕ) (A:Fin n→Fin n→ℝ), HasNonrealEigen A →
    ∃ η:ℝ,0<η ∧ ∀ B:Fin n→Fin n→ℝ, (∀i j,|B i j-A i j|<η)→HasNonrealEigen B

end
end DB
