import Competition
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
/-- The canonical finite-coordinate product sigma algebra on real matrices. -/
instance matMeasurableSpace (ι : Type*) : MeasurableSpace (Mat ι) := by
  change MeasurableSpace (ι → ι → ℝ)
  infer_instance
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
theorem positive_product_cols (B C : Mat ι) (hB : MNN B) (h : MPP (C*B)) :
    noZeroCols B := by
  intro j
  by_contra! hj
  let i : ι := Classical.choice inferInstance
  have he : (C*B) i j=0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k hk
    rw [le_antisymm (hj k) (hB k j),mul_zero]
  have hp := h i j
  rw [he] at hp
  exact lt_irrefl _ hp
theorem positive_product_rows (B C : Mat ι) (hB : MNN B) (h : MPP (B*C)) :
    noZeroRows B := by
  intro i
  by_contra! hi
  let j : ι := Classical.choice inferInstance
  have he : (B*C) i j=0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k hk
    rw [le_antisymm (hi k) (hB i k),zero_mul]
  have hp := h i j
  rw [he] at hp
  exact lt_irrefl _ hp
theorem no_zero_from_primitive (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (B : Ω→Mat ι) (hB : ∀ω,MNN (B ω))
    (hprim : ∃N : ℕ,0<N ∧ ∀ᵐ ω ∂μ,∀ n≥N,MPP (linProd T B n ω)) :
    ∀ᵐ ω ∂μ,noZeroRows (B ω) ∧ noZeroCols (B ω) := by
  obtain ⟨N,hN,h⟩ := hprim
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hp : ∀ᵐ ω ∂μ,MPP (linProd T B (k+1) ω) := h.mono (fun _ hw=>hw _ le_rfl)
  have hp' := ((hT.symm T).iterate k).quasiMeasurePreserving.ae hp
  filter_upwards [hp,hp'] with ω ho hpω
  have hcol : noZeroCols (B ω) := by
    rw [linProd] at ho
    exact positive_product_cols _ _ (hB ω) ho
  have hrow : noZeroRows (B ω) := by
    rw [lin_tail,inverse_iterate] at hpω
    exact positive_product_rows _ _ (hB ω) hpω
  exact ⟨hrow,hcol⟩
def revMat (T : Ω ≃ᵐ Ω) (B : Ω→Mat ι) (ω : Ω) : Mat ι := (B (T.symm ω)).transpose
theorem rev_prod (T : Ω ≃ᵐ Ω) (B : Ω→Mat ι) (n : ℕ) (ω : Ω) :
    linProd T.symm (revMat T B) n ω=(linProd T B n (T.symm^[n] ω)).transpose := by
  induction n generalizing ω with
  | zero=>simp [linProd]
  | succ n ih =>
    rw [linProd,ih,Function.iterate_succ_apply,lin_tail,inverse_iterate,Matrix.transpose_mul]
    rfl
theorem rev_nn (T : Ω ≃ᵐ Ω) (B : Ω→Mat ι) (hB : ∀ω,MNN (B ω)) :
    ∀ω,MNN (revMat T B ω) := fun ω i j=>hB (T.symm ω) j i
theorem rev_primitive (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (B : Ω→Mat ι) (h : ∃N : ℕ,0<N ∧ ∀ᵐ ω ∂μ,∀ n≥N,MPP (linProd T B n ω)) :
    ∀ᵐ ω ∂μ,∃ n : ℕ,0<n ∧ MPP (linProd T.symm (revMat T B) n ω) := by
  obtain ⟨N,hN,hp⟩ := h
  have hp0 : ∀ᵐ ω ∂μ,MPP (linProd T B N ω) := hp.mono (fun _ h=>h _ le_rfl)
  have hp1 := ((hT.symm T).iterate N).quasiMeasurePreserving.ae hp0
  filter_upwards [hp1] with ω hw
  refine ⟨N,hN,?_⟩
  rw [rev_prod]
  exact fun i j=>hw j i
theorem rev_no_zero (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (B : Ω→Mat ι) (h : ∀ᵐ ω ∂μ,noZeroRows (B ω) ∧ noZeroCols (B ω)) :
    ∀ᵐ ω ∂μ,noZeroRows (revMat T B ω) ∧ noZeroCols (revMat T B ω) := by
  filter_upwards [(hT.symm T).quasiMeasurePreserving.ae h] with ω hw
  exact ⟨hw.2,hw.1⟩
theorem mat_entry_measurable (D : Ω→Mat ι) (hD : Measurable D) (i j : ι) :
    Measurable fun ω=>D ω i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hD)
theorem rev_measurable (T : Ω ≃ᵐ Ω) (B : Ω→Mat ι) (hB : Measurable B) :
    Measurable (revMat T B) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (mat_entry_measurable B hB j i).comp T.symm.measurable
def matrixGood (D : Ω→Mat ι) : Set Ω := {ω| MNN (D ω) ∧ noZeroRows (D ω) ∧ noZeroCols (D ω)}
theorem matrixGood_measurable (D : Ω→Mat ι) (hD : Measurable D) :
    MeasurableSet (matrixGood D) := by
  have h1 : MeasurableSet {ω | MNN (D ω)} := by
    rw [show {ω|MNN (D ω)}=⋂ i,⋂ j,{ω | 0≤D ω i j} by ext ω; simp [MNN]]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>
      measurableSet_le measurable_const (mat_entry_measurable D hD i j)
  have h2 : MeasurableSet {ω | noZeroRows (D ω)} := by
    rw [show {ω|noZeroRows (D ω)}=⋂ i,⋃ j,{ω|0<D ω i j} by ext ω; simp [noZeroRows]]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iUnion fun j=>
      measurableSet_lt measurable_const (mat_entry_measurable D hD i j)
  have h3 : MeasurableSet {ω | noZeroCols (D ω)} := by
    rw [show {ω|noZeroCols (D ω)}=⋂ j,⋃ i,{ω|0<D ω i j} by ext ω; simp [noZeroCols]]
    exact MeasurableSet.iInter fun j=>MeasurableSet.iUnion fun i=>
      measurableSet_lt measurable_const (mat_entry_measurable D hD i j)
  exact h1.inter (h2.inter h3)
def repair (D : Ω→Mat ι) : Ω→Mat ι := by
  classical
  exact (matrixGood D).piecewise D (fun _=>1)
theorem repair_measurable (D : Ω→Mat ι) (hD : Measurable D) : Measurable (repair D) :=
  hD.piecewise (matrixGood_measurable D hD) measurable_const
theorem repair_good (D : Ω→Mat ι) (ω : Ω) :
    MNN (repair D ω) ∧ noZeroRows (repair D ω) ∧ noZeroCols (repair D ω) := by
  classical
  by_cases h : ω∈matrixGood D
  · rw [repair,Set.piecewise_eq_of_mem _ _ _ h]
    exact h
  · rw [repair,Set.piecewise_eq_of_notMem _ _ _ h]
    refine ⟨?_,?_,?_⟩
    · intro i j; simp [Matrix.one_apply]; split <;> norm_num
    · intro i; exact ⟨i,by simp⟩
    · intro j; exact ⟨j,by simp⟩
theorem repair_ae (μ : Measure Ω) (D : Ω→Mat ι)
    (hgood : ∀ᵐω ∂μ,ω∈matrixGood D) : repair D=ᵐ[μ] D := by
  classical
  filter_upwards [hgood] with ω hw
  exact Set.piecewise_eq_of_mem _ _ _ hw
theorem linProd_congr_ae (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (D E : Ω→Mat ι) (h : D=ᵐ[μ] E) (n : ℕ) :
    linProd T D n=ᵐ[μ] linProd T E n := by
  induction n with
  | zero=>exact Filter.EventuallyEq.rfl
  | succ n ih =>
    filter_upwards [h,hT.quasiMeasurePreserving.ae ih] with ω hω hTω
    simp only [linProd,hω,hTω]
/-- Exact linear specialization of Evstigneev–Pirogov 2006 preprint
Theorem 1(a), Positivity 14 (2010), 43–57: complete monotonicity means
nonnegative matrix with no zero columns or rows (p3), and (C) means an
eventually strictly positive product. This is a typed known external
theorem, not an axiom or nonlinear extinction claim. -/
def EPInput (μ : Measure Ω) (T : Ω ≃ᵐ Ω) : Prop :=
  ∀ D : Ω→Mat ι, Measurable D →
    (∀ω,MNN (D ω) ∧ noZeroRows (D ω) ∧ noZeroCols (D ω)) →
    (∀ᵐ ω ∂μ,∃ n : ℕ,0<n ∧ MPP (linProd T D n ω)) →
    ∃ (w : Ω→Vec ι) (r : Ω→ℝ), Measurable w ∧ Measurable r ∧
      ∀ᵐ ω ∂μ, PP (w ω) ∧ (∑ i,w ω i)=1 ∧ 0<r ω ∧
        D ω *ᵥ w ω = r ω • w (T ω)
def Dual (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (B : Ω→Mat ι) (w : Ω→Vec ι) (r : Ω→ℝ) : Prop :=
  Measurable w ∧ Measurable r ∧ ∀ᵐ ω ∂μ,
    PP (w ω) ∧ (∑ i,w ω i)=1 ∧ 0<r ω ∧ (B ω).transpose *ᵥ w (T ω)=r ω • w ω
/-- Derive the future dual covector of the precise primitive cocycle. The
null-set repair supplies the pointwise complete monotonicity of the prior
theorem; the shift reversal and transpose are proved above. -/
theorem dual_from_EP (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (B : Ω→Mat ι) (hB : ∀ω,MNN (B ω)) (hBm : Measurable B)
    (hprim : ∃N : ℕ,0<N ∧ ∀ᵐω ∂μ,∀ n≥N,MPP (linProd T B n ω))
    (hEP : EPInput (ι:=ι) μ T.symm) : ∃ w r,Dual μ T B w r := by
  let D := revMat T B
  have hD : Measurable D := rev_measurable T B hBm
  have hDnn := rev_nn T B hB
  have hDnz := rev_no_zero μ T hT B (no_zero_from_primitive μ T hT B hB hprim)
  have hg : ∀ᵐω ∂μ,ω∈matrixGood D := by
    filter_upwards [hDnz] with ω hw
    exact ⟨hDnn ω,hw⟩
  have he := repair_ae μ D hg
  have hp := rev_primitive μ T hT B hprim
  have heall : ∀ᵐω ∂μ,∀n : ℕ,linProd T.symm (repair D) n ω=linProd T.symm D n ω := by
    rw [ae_all_iff]; intro n
    exact linProd_congr_ae μ T.symm (hT.symm T) _ _ he n
  have hrepprim : ∀ᵐω ∂μ,∃n : ℕ,0<n ∧ MPP (linProd T.symm (repair D) n ω) := by
    filter_upwards [hp,heall] with ω hw hall
    obtain ⟨n,hn,hnp⟩ := hw
    exact ⟨n,hn,(hall n).symm ▸ hnp⟩
  obtain ⟨w,r,hw,hr,hwr⟩ := hEP (repair D) (repair_measurable D hD) (repair_good D) hrepprim
  refine ⟨w,r∘T,hw,hr.comp T.measurable,?_⟩
  have hcov : ∀ᵐω ∂μ, D ω *ᵥ w ω=r ω • w (T.symm ω) := by
    filter_upwards [hwr,he] with ω hh hDω
    rw [← hDω]
    exact hh.2.2.2
  filter_upwards [hwr,hT.quasiMeasurePreserving.ae hwr,hT.quasiMeasurePreserving.ae hcov] with ω h1 h2 h3
  refine ⟨h1.1,h1.2.1,h2.2.2.1,?_⟩
  change (B ω).transpose *ᵥ w (T ω)=r (T ω) • w ω
  simpa [D,revMat] using h3
end
end BS
