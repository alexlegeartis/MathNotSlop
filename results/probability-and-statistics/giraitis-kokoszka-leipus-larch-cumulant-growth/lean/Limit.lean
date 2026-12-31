import Chaos
namespace Larch
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory Finset Filter Topology
def four (a b c d : Ω→ℝ) (g : Groups) : Ω→ℝ :=
  if g=0 then a else if g=1 then b else if g=2 then c else d
lemma four_prod (a b c d : Ω→ℝ) (x : Ω) :
    (∏ g : Groups,four a b c d g x)=a x*b x*c x*d x := by
  simp [Groups,Fin.prod_univ_succ,four]; ring
lemma center_center {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω→ℝ} (hf : Integrable f μ) :
    center μ (center μ f)=center μ f := by
  funext x
  have H : (∫ y,center μ f y ∂μ)=0 := by
    unfold center
    rw [integral_sub hf (integrable_const _),integral_const]
    simp
  change center μ f x-(∫ y,center μ f y ∂μ)=center μ f x
  rw [H,sub_zero]
lemma cov_center {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω→ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    cov μ (center μ f) (center μ g)=cov μ f g := by
  unfold cov
  rw [center_center hf,center_center hg]
lemma cum4_center {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Groups→Ω→ℝ)
    (hX : ∀ g,Integrable (X g) μ) :
    cum4 μ (fun g=>center μ (X g))=cum4 μ X := by
  unfold cum4
  simp only [center_center (hX _),cov_center (hX _) (hX _)]
lemma cov_symm (μ : Measure Ω) (f g : Ω→ℝ) : cov μ f g=cov μ g f := by
  unfold cov
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>mul_comm _ _)
lemma cum4_four_rotate (μ : Measure Ω) (a b c d : Ω→ℝ) :
    cum4 μ (four a b c d)=cum4 μ (four b c d a) := by
  unfold cum4
  have H (x : Ω) : (∏ g : Groups, center μ (four a b c d g) x) =
      (∏ g : Groups, center μ (four b c d a g) x) := by
    simp [Groups,Fin.prod_univ_succ,four]; ring
  have HH := integral_congr_ae (μ:=μ) (Eventually.of_forall H)
  rw [HH]
  simp [four]
  rw [cov_symm μ a d,cov_symm μ a c,cov_symm μ a b]
  ring

def groupZ (h r s : ℤ) (g : Groups) : ℤ :=
  if g=0 then 0 else if g=1 then h else if g=2 then r else s
def rawC (μ : Measure Ω) (R : ℤ→Ω→ℝ) (h r s : ℤ) : ℝ :=
  cum4 μ (fun g x=>(R (groupZ h r s g) x)^2)
def shiftedC (μ : Measure Ω) (R : ℤ→Ω→ℝ) (h r s : ℤ) : ℝ :=
  cum4 μ (fun g=>Y μ R (groupZ h r s g))
def sourceC (μ : Measure Ω) (R : ℤ→Ω→ℝ) (h r s : ℤ) : ℝ :=
  cum4 μ (four (Y μ R h) (Y μ R r) (Y μ R s) (Y μ R 0))
lemma sourceC_eq (μ : Measure Ω) (R : ℤ→Ω→ℝ) (h r s : ℤ) :
    sourceC μ R h r s=shiftedC μ R h r s := by
  rw [sourceC,shiftedC]
  have HE : (fun g=>Y μ R (groupZ h r s g))=four (Y μ R 0) (Y μ R h) (Y μ R r) (Y μ R s) := by
    funext g; fin_cases g <;> simp [groupZ,four]
  rw [HE]
  exact (cum4_four_rotate μ (Y μ R 0) (Y μ R h) (Y μ R r) (Y μ R s)).symm
lemma shiftedC_raw {μ : Measure Ω} [IsProbabilityMeasure μ] (R : ℤ→Ω→ℝ)
    (hR : ∀ t,MemLp (fun x=>(R t x)^2) 4 μ) (h r s : ℤ) :
    shiftedC μ R h r s=rawC μ R h r s :=
  cum4_center (fun g x=>(R (groupZ h r s g) x)^2)
    (fun g=>(hR (groupZ h r s g)).integrable (by norm_num))

def truncC (μ : Measure Ω) (b : ℕ→ℝ) (K h r s : ℕ) : ℝ :=
  cum4 μ (fun g x=>(returnTrunc b K (groupTimes h r s g) x)^2)
lemma truncC_diagram (wick : WickPolynomialLaw) {μ : Measure Ω} (hμ : GaussianLaw μ)
    (b : ℕ→ℝ) (K h r s : ℕ) :
    truncC μ b K h r s =
    diagramPolynomial (I:=SqPath K) (fun _=>sqWeight b) (fun g=>sqTimes (groupTimes h r s g)) := by
  unfold truncC
  have H : (fun g x=>(returnTrunc b K (groupTimes h r s g) x)^2)=
      randomPoly (I:=SqPath K) (fun _=>sqWeight b) (fun g=>sqTimes (groupTimes h r s g)) := by
    funext g x
    exact squareExpansion b K (groupTimes h r s g) x
  rw [H]
  exact wick μ hμ _ _ _

lemma groupTimes_eq (h r s : ℕ) (g : Groups) :
    groupTimes h r s g=groupZ (h:ℤ) (r:ℤ) (s:ℤ) g := by rfl
/-- Limit transfer for the entire exact ordered finite term sum. The cutoff is increased
past every selected path before taking the L^4 cumulant limit. -/
theorem finite_lower_actual (wick : WickPolynomialLaw) (cont : CumulantContinuity)
    (sqcont : SquareContinuity) {μ : Measure Ω} (hμ : GaussianLaw μ)
    (b : ℕ→ℝ) (hb : ∀ j,0≤b j) (R : ℤ→Ω→ℝ)
    (hR : ∀ t,MemLp (R t) 8 μ ∧ (∀ n,MemLp (returnTrunc b n t) 8 μ) ∧
      convergesLp μ 8 (fun n=>returnTrunc b n t) (R t))
    (M h r s : ℕ) (hh : 0<h) :
    4*b (h-1)^2*lagSum b M r*lagSum b M s≤sourceC μ R h r s := by
  letI : IsProbabilityMeasure μ := hμ.probability
  have H (t : ℤ) := sqcont μ hμ.probability (fun n=>returnTrunc b n t) (R t)
    (hR t).2.1 (hR t).1 (hR t).2.2
  have HT : Tendsto (fun n=>truncC μ b n h r s) atTop (𝓝 (rawC μ R h r s)) := by
    unfold truncC rawC
    simp only [groupTimes_eq]
    exact cont μ hμ.probability _ _ (fun n g=>(H (groupZ h r s g)).1 n)
      (fun g=>(H (groupZ h r s g)).2.1) (fun g=>(H (groupZ h r s g)).2.2)
  rw [sourceC_eq,shiftedC_raw R (fun t=>(H t).2.1)]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds HT
  apply eventually_atTop.2
  refine ⟨max (max (max (max 2 h) M) (r+M)) (s+M),?_⟩
  intro K hK
  change 4*b (h-1)^2*lagSum b M r*lagSum b M s≤truncC μ b K h r s
  rw [truncC_diagram wick hμ]
  exact finite_two_tails b hb (by omega) hh (by omega) (by omega) (by omega) (by omega)

end
end Larch
#print axioms Larch.finite_lower_actual
