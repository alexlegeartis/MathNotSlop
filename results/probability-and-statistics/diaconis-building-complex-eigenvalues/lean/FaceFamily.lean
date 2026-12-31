import Faces
import ChosenSpans

namespace DB
open Function Finset
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

/-- The actual proper nonempty faces in Diaconis' lower-dimensional
simplex convention (vertices and edges of this rank-three building). -/
def ProperFace := {F:Face // 0<F.val.card ∧ F.val.card<3}
instance : Finite ProperFace := Subtype.finite
instance : Fintype ProperFace := Fintype.ofFinite _
def selectedProper (c:Choice) : ProperFace := ⟨selectedFace c,by simp [selectedFace]⟩
instance : Nonempty ProperFace := ⟨selectedProper 0⟩

/- A single perturbation argument covers every finite choice of
admissible faces containing the four selected vertices. -/
section Family
variable {α:Type} [Fintype α] [Nonempty α]

def weight0 (sel:Choice→α) (F:α) : ℝ := by
  classical
  exact (∑c:Choice, if sel c=F then (1:ℝ) else 0)/4

def weightU (_:α) : ℝ := 1/(Fintype.card α:ℝ)
def weightT (sel:Choice→α) (t:ℝ) (F:α) : ℝ := (1-t)*weight0 sel F+t*weightU F

theorem weight0_nn (sel:Choice→α) (F:α) : 0≤weight0 sel F := by
  unfold weight0
  positivity

theorem weight0_sum (sel:Choice→α) : ∑F,weight0 sel F=1 := by
  classical
  unfold weight0
  rw [←sum_div,sum_comm]
  simp

theorem weightU_pos (F:α) : 0<weightU F := by
  have hc:Fintype.card α>0:=Fintype.card_pos
  unfold weightU
  positivity

theorem weightU_sum : ∑F:α,weightU F=1 := by
  have hc:(Fintype.card α:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  simp [weightU,hc,div_eq_mul_inv]

theorem weightT_pos (sel:Choice→α) (t:ℝ) (ht:0<t) (ht':t<1) (F:α) : 0<weightT sel t F :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (weight0_nn sel F)) (mul_pos ht (weightU_pos F))

theorem weightT_sum (sel:Choice→α) (t:ℝ) : ∑F,weightT sel t F=1 := by
  unfold weightT
  rw [sum_add_distrib,←mul_sum,←mul_sum,weight0_sum,weightU_sum]
  ring

def familyMatrix (p:α→State→State) (w:α→ℝ) (i j:State) : ℝ :=
  ∑F,w F*(if p F i=j then 1 else 0)

theorem family_stochastic (p:α→State→State) (w:α→ℝ)
    (hw:∀F,0≤w F) (hs:∑F,w F=1) : RowStochastic (familyMatrix p w) := by
  classical
  constructor
  · intro i j
    apply sum_nonneg
    intro F _
    exact mul_nonneg (hw F) (by split_ifs <;> norm_num)
  · intro i
    unfold familyMatrix
    rw [sum_comm]
    simp only [←mul_sum]
    simp [hs]

theorem family_base (p:α→State→State) (sel:Choice→α)
    (hsel:∀c,p (sel c)=fun i=>fpr i c) :
    familyMatrix p (weight0 sel)=chosenMatrix := by
  classical
  funext i j
  unfold familyMatrix weight0 chosenMatrix
  simp_rw [div_mul_eq_mul_div,sum_mul]
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro c hc
  calc
    (∑ F:α,(if sel c=F then (1:ℝ) else 0)*(if p F i=j then 1 else 0)) =
      ∑ F:α,if F=sel c then (if p F i=j then (1:ℝ) else 0) else 0 := by
        apply sum_congr rfl
        intro F _
        by_cases he:F=sel c
        · simp [he]
        · simp [he,Ne.symm he]
    _ = _ := by simp [hsel]

theorem family_mix (p:α→State→State) (sel:Choice→α) (t:ℝ) (i j:State) :
    familyMatrix p (weightT sel t) i j=(1-t)*familyMatrix p (weight0 sel) i j+t*familyMatrix p weightU i j := by
  unfold familyMatrix weightT
  simp_rw [add_mul,mul_assoc]
  rw [sum_add_distrib,←mul_sum,←mul_sum]

theorem family_positive (embed:α→Face) (sel:Choice→α)
    (hsel:∀c,embed (sel c)=selectedFace c)
    (hP:AllFaceProjections) (hS:SpectralOpenness) :
    ∃ (p:α→State→State) (w:α→ℝ),
      (∀F,IsNearest Adj (FaceResidue (embed F)) (p F)) ∧ (∀F,0<w F) ∧ (∑F,w F=1) ∧
      RowStochastic (familyMatrix p w) ∧ HasNonrealEigen (familyMatrix p w) := by
  choose p0 hp0 using hP
  let p:=p0∘embed
  have hp:∀F,IsNearest Adj (FaceResidue (embed F)) (p F):=fun F=>hp0 (embed F)
  have he:∀c,p (sel c)=fun i=>fpr i c:=by
    intro c
    change p0 (embed (sel c))=_
    rw [hsel]
    exact selectedFace_projection p0 hp0 c
  obtain ⟨η,hη,hclose⟩:=hS 315 chosenMatrix chosen_nonreal
  let t:ℝ:=min (η/2) (1/2)
  have ht:0<t:=lt_min (by linarith) (by norm_num)
  have ht':t<1:=(min_le_right _ _).trans_lt (by norm_num)
  have htη:t<η:=(min_le_left _ _).trans_lt (by linarith)
  refine ⟨p,weightT sel t,hp,weightT_pos sel t ht ht',weightT_sum sel t,?_,?_⟩
  · exact family_stochastic p _ (fun F=>(weightT_pos sel t ht ht' F).le) (weightT_sum sel t)
  · apply hclose
    intro i j
    have hu:=family_stochastic p weightU (fun F=>(weightU_pos F).le) weightU_sum
    have hdiff: |familyMatrix p weightU i j-chosenMatrix i j|≤1 := by
      rw [abs_le]
      constructor <;> linarith [hu.1 i j,entry_le_one hu i j,chosen_stochastic.1 i j,entry_le_one chosen_stochastic i j]
    rw [family_mix,family_base p sel he]
    have hei:(1-t)*chosenMatrix i j+t*familyMatrix p weightU i j-chosenMatrix i j=
        t*(familyMatrix p weightU i j-chosenMatrix i j):=by ring
    rw [hei,abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le hdiff).trans_lt htη

end Family

theorem all_positive (hP:AllFaceProjections) (hS:SpectralOpenness) :
    ∃ (p:Face→State→State) (w:Face→ℝ),
      (∀F,IsNearest Adj (FaceResidue F) (p F)) ∧ (∀F,0<w F) ∧ (∑F,w F=1) ∧
      RowStochastic (familyMatrix p w) ∧ HasNonrealEigen (familyMatrix p w) :=
  family_positive (α:=Face) id selectedFace (fun _=>rfl) hP hS

theorem proper_positive (hP:AllFaceProjections) (hS:SpectralOpenness) :
    ∃ (p:ProperFace→State→State) (w:ProperFace→ℝ),
      (∀F,IsNearest Adj (FaceResidue F.val) (p F)) ∧ (∀F,0<w F) ∧ (∑F,w F=1) ∧
      RowStochastic (familyMatrix p w) ∧ HasNonrealEigen (familyMatrix p w) :=
  family_positive (α:=ProperFace) Subtype.val selectedProper (fun _=>rfl) hP hS

end
end DB
