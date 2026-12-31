import BranchCount
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators
namespace PB
noncomputable section
variable {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
variable (T : CylinderSystem C) {s : ℝ}

structure TreeChoice where
  plus : ℕ→C
  minus : ℕ→C
  plus_mem : ∀j,plus j∈T.cyl j
  minus_mem : ∀j,minus j∈T.cyl j
  diameter : ∀j,edist (plus j) (minus j)=ediam (T.cyl j)

def halfZeta (t : ℝ) : ℝ := ∑' j,(weightReal T j)^t
def treeHalfTrace (τ : TreeChoice T) (f : C→ℝ) (t : ℝ) : ℝ :=
  ∑' j,((f (τ.plus j)+f (τ.minus j))/2)*(weightReal T j)^t
def descendantZeta (i : ℕ) (t : ℝ) : ℝ := ∑' j,(descWeight T i j)^t

def ZetaLaw (μ : Measure C) (τ : TreeChoice T) (s R : ℝ) : Prop :=
  (∀ t, s<t→Summable (fun j=>(weightReal T j)^t)) ∧
  Tendsto (fun t=>(t-s)*halfZeta T t) (𝓝[>]s) (𝓝 R) ∧
  (∀ f : C→ℝ,Continuous f→Tendsto (fun t=>treeHalfTrace T τ f t/halfZeta T t)
    (𝓝[>]s) (𝓝 (∫ y,f y ∂μ)))

theorem weightReal_pos (j : ℕ) : 0<weightReal T j :=
  ENNReal.toReal_pos (T.diameter_pos _).ne' (T.diameter_finite _).ne
theorem descWeight_nonneg (i j : ℕ) : 0≤descWeight T i j := by
  classical
  unfold descWeight
  split_ifs
  · exact (weightReal_pos T j).le
  · rfl
theorem descent_residue (hs : 0<s) (μ : Measure C) [IsProbabilityMeasure μ]
    (τ : TreeChoice T) {R : ℝ} (hR : 0<R) (hLaw : ZetaLaw T μ τ s R) (i : ℕ) :
    Tendsto (fun t=>(t-s)*descendantZeta T i t) (𝓝[>]s) (𝓝 (R*(μ (T.cyl i)).toReal)) := by
  classical
  let f : C→ℝ := (T.cyl i).indicator 1
  have hf : Continuous f := IsClopen.continuous_indicator ⟨(T.clopen i).2,(T.clopen i).1⟩ continuous_const
  have hf1 (y : C) : 0≤f y ∧ f y≤1 := by unfold f; by_cases h : y∈T.cyl i <;> simp [h]
  let a (j : ℕ) : ℝ := (f (τ.plus j)+f (τ.minus j))/2 -
    (if T.cyl j⊆T.cyl i then 1 else 0)
  have ha (j : ℕ) (hj : ¬T.cyl i⊆T.cyl j) : a j=0 := by
    unfold a
    by_cases hsub : T.cyl j⊆T.cyl i
    · simp [hsub,f,hsub (τ.plus_mem j),hsub (τ.minus_mem j)]
    · have hdis : Disjoint (T.cyl i) (T.cyl j) := by
        by_contra hn
        exact (T.nested i j hn).elim hj hsub
      have hp : τ.plus j∉T.cyl i := fun h=>Set.disjoint_left.mp hdis h (τ.plus_mem j)
      have hm : τ.minus j∉T.cyl i := fun h=>Set.disjoint_left.mp hdis h (τ.minus_mem j)
      simp [hsub,f,hp,hm]
  let F : Finset ℕ := (T.finite_ancestors i).toFinset
  have hFin (j : ℕ) (hj : j∉F) : a j=0 := ha j (by simpa [F] using hj)
  have hτ (t : ℝ) (ht : s<t) :
      treeHalfTrace T τ f t=descendantZeta T i t+∑ j∈F,a j*(weightReal T j)^t := by
    let g (j : ℕ) : ℝ := (descWeight T i j)^t
    let e (j : ℕ) : ℝ := a j*(weightReal T j)^t
    have hg : Summable g := by
      apply Summable.of_nonneg_of_le (fun j=>Real.rpow_nonneg (descWeight_nonneg T i j) _) _ (hLaw.1 t ht)
      intro j
      unfold descWeight
      split_ifs with h
      · rfl
      · rw [Real.zero_rpow (hs.trans ht).ne']
        exact Real.rpow_nonneg (weightReal_pos T j).le _
    have he : Summable e := summable_of_ne_finset_zero (s:=F) (fun j hj=>by simp [e,hFin j hj])
    have hsum : (fun j=>((f (τ.plus j)+f (τ.minus j))/2)*(weightReal T j)^t)=fun j=>g j+e j := by
      funext j
      unfold g e a descWeight
      split_ifs
      · ring
      · rw [Real.zero_rpow (hs.trans ht).ne']
        ring
    unfold treeHalfTrace descendantZeta
    have heeq : (∑' j,e j)=∑ j∈F,e j := tsum_eq_sum (s:=F) (fun j hj=>by simp [e,hFin j hj])
    rw [hsum,hg.tsum_add he,heeq]
  have hZ (t : ℝ) (ht : s<t) : halfZeta T t≠0 := by
    unfold halfZeta
    have hh := (hLaw.1 t ht).le_tsum 0 (fun j _=>Real.rpow_nonneg (weightReal_pos T j).le _)
    exact ((Real.rpow_pos_of_pos (weightReal_pos T 0) t).trans_le hh).ne'
  have ht1 := hLaw.2.1.mul (hLaw.2.2 f hf)
  have hi : (∫ y,f y ∂μ)=(μ (T.cyl i)).toReal := integral_indicator_one (T.clopen i).1.measurableSet
  rw [hi] at ht1
  have ht2 : Tendsto (fun t=>(t-s)*treeHalfTrace T τ f t) (𝓝[>]s) (𝓝 (R*(μ (T.cyl i)).toReal)) := by
    apply ht1.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change s<t at ht
    field_simp [hZ t ht]
    <;> ring
  have hc : Continuous (fun t : ℝ=>∑ j∈F,a j*(weightReal T j)^t) := by
    apply continuous_finset_sum
    intro j _
    exact (Real.continuous_const_rpow (weightReal_pos T j).ne').const_mul _
  have hE : Tendsto (fun t=>(t-s)*(∑ j∈F,a j*(weightReal T j)^t)) (𝓝[>]s) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ=>t-s) (𝓝[>]s) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (show 𝓝[>]s≤𝓝 s from nhdsWithin_le_nhds)).sub (tendsto_const_nhds (x:=s))
    simpa using h1.mul ((hc.continuousAt (x:=s)).tendsto.mono_left nhdsWithin_le_nhds)
  have h := ht2.sub hE
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change s<t at ht
  rw [hτ t ht]
  ring

#print axioms descent_residue
end
end PB
