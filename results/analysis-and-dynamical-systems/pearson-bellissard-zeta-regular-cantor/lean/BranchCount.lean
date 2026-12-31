import Domination
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section
variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) {s : ℝ}

def weightReal (j : ℕ) : ℝ := (ediam (T.cyl j)).toReal
def descWeight (i j : ℕ) : ℝ := by
  classical
  exact if T.cyl j⊆T.cyl i then weightReal T j else 0
def above (i : ℕ) (ρ : ℝ) : Set ℕ := {j | ρ<descWeight T i j}
def AtMostChildren (D : ℕ) : Prop :=
  ∀ i, {j | T.cyl j ⊂ T.cyl i ∧ ∀ k, T.cyl j⊂T.cyl k→¬ T.cyl k⊂T.cyl i}.encard≤(D:ℕ∞)

-- Precisely the published estimate in PB proof of Theorem 2, §6.3:
-- split a vertex into its children, increasing cardinal by degree−1.
-- Applied to the subtree starting at i.
def BranchCountingInput : Prop :=
  ∀ D, 2≤D → AtMostChildren T D →
  ∀ (i : ℕ) (ρ : ℝ),0<ρ →
    (above T i ρ).Finite ∧
    ∃ F : Finset ℕ,
      T.cyl i ⊆ ⋃ j∈F,T.cyl j ∧
      (∀ j∈F,ediam (T.cyl j)≤ENNReal.ofReal ρ) ∧
      F.card≤1+(D-1)*(above T i ρ).ncard

-- The cost inequality which feeds the residue argument.
theorem eventual_count_lower (hs : 0<s) (i : ℕ) {a : ℝ≥0∞}
    (ha : a<(μH[s] : Measure C) (T.cyl i))
    {D : ℕ} (hD : 2≤D) (hdeg : AtMostChildren T D) (prior : BranchCountingInput T) :
    ∃ r : ℝ,0<r ∧ ∀ ρ : ℝ,0<ρ→ρ<r→
      a≤(↑(1+(D-1)*(above T i ρ).ncard):ℝ≥0∞)*(ENNReal.ofReal ρ)^s := by
  rw [hausdorffMeasure_apply] at ha
  obtain ⟨r,hr⟩:=lt_iSup_iff.mp ha
  obtain ⟨hrpos,hr⟩:=lt_iSup_iff.mp hr
  obtain ⟨n,hn⟩:=(rho_zero.eventually (gt_mem_nhds hrpos)).exists
  refine ⟨(rho n).toReal,ENNReal.toReal_pos (rho_pos n).ne' ENNReal.ofReal_lt_top.ne,?_⟩
  intro ρ hρ hρr
  have hr' : ENNReal.ofReal ρ≤r := by
    have hh := ENNReal.ofReal_lt_ofReal_iff (p:=ρ) (ENNReal.toReal_pos (rho_pos n).ne' ENNReal.ofReal_lt_top.ne)
    have hlt : ENNReal.ofReal ρ<ENNReal.ofReal (rho n).toReal := hh.mpr hρr
    rw [ENNReal.ofReal_toReal (a:=rho n) (by unfold rho; exact ENNReal.ofReal_ne_top)] at hlt
    exact hlt.le.trans hn.le
  obtain ⟨_,F,hF,hdiam,hcount⟩:=prior D hD hdeg i ρ hρ
  let G (j : ℕ) : Set C := if j∈F then T.cyl j else ∅
  have hcov : T.cyl i⊆⋃ j,G j := by
    intro x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hF hx)
    obtain ⟨hj',hxj⟩:=mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j,by simp [G,hj',hxj]⟩
  have hd : ∀ j,ediam (G j)≤r := by
    intro j
    unfold G; split_ifs with hj
    · exact (hdiam j hj).trans hr'
    · simp
  have hcost : a≤∑' j,⨆ _ : (G j).Nonempty,ediam (G j)^s :=
    hr.le.trans (iInf₂_le_of_le G hcov (iInf_le_of_le hd le_rfl))
  have hbound (j : ℕ) : (⨆ _ : (G j).Nonempty,ediam (G j)^s)≤
      if j∈F then (ENNReal.ofReal ρ)^s else 0 := by
    unfold G
    split_ifs with hj
    · apply iSup_le
      intro _
      exact ENNReal.rpow_le_rpow (hdiam j hj) hs.le
    · simp
  refine hcost.trans ((ENNReal.tsum_le_tsum hbound).trans ?_)
  rw [tsum_eq_sum (s:=F) (fun j hj=>by simp [hj])]
  simp only [Finset.sum_ite_mem,Finset.inter_self,Finset.sum_const,nsmul_eq_mul]
  gcongr
#print axioms eventual_count_lower
end
end PB
