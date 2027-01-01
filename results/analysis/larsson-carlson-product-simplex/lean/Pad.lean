import Counter
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology Finset
namespace Carlson
noncomputable section

/-- The universal property with both dimension parameters fixed. -/
def UniversalAt (p:Params) (k n:ℕ) (s:Fin k→ℝ) : Prop :=
  ∀ (Ω:Fin n→Type) (m:∀ i,MeasurableSpace (Ω i)),
    letI := m
    ∀ (μ:∀ i,Measure (Ω i)), (∀ i,SigmaFinite (μ i)) → ∀ (w:∀ i,Weights (Ω i)),
      ProductHyp p k n s μ w → Holds p (Measure.pi μ) (productWeights w)

def padMass {k:ℕ} (j:ℕ) (m:Fin k→ℤ→ℝ≥0) : Fin (k+j)→ℤ→ℝ≥0 :=
  Fin.append m (fun _=>unitMass)

def oneWeights : Weights ℤ := unitWeights (fun _=>1) measurable_const
def padWeights {k:ℕ} (j:ℕ) (w:Fin k→Weights ℤ) : Fin (k+j)→Weights ℤ :=
  Fin.append w (fun _=>oneWeights)

def padPoint {k:ℕ} (j:ℕ) (x:Fin k→ℤ) : Fin (k+j)→ℤ :=
  Fin.append x (fun _=>0)

def truncPoint {k j:ℕ} (y:Fin (k+j)→ℤ) : Fin k→ℤ := fun i=>y (Fin.castAdd j i)
lemma trunc_pad {k j:ℕ} (x:Fin k→ℤ) : truncPoint (j:=j) (padPoint j x)=x := by
  funext i; simp [truncPoint,padPoint]

lemma pad_injective {k:ℕ} (j:ℕ) : Function.Injective (padPoint (k:=k) j) := by
  intro x y he
  simpa only [trunc_pad] using congrArg (truncPoint (j:=j)) he

lemma pad_product {k j:ℕ} (m:Fin k→ℤ→ℝ≥0) (x:Fin k→ℤ) :
    Measure.pi (fun i=>atomic (padMass j m i)) {padPoint j x} =
      Measure.pi (fun i=>atomic (m i)) {x} := by
  rw [product_atom_single,product_atom_single,Fin.prod_univ_add]
  simp [padMass,padPoint,unitMass]

lemma pad_weightT {k j:ℕ} (w:Fin k→Weights ℤ) (x:Fin k→ℤ) :
    (productWeights (padWeights j w)).w (padPoint j x)=(productWeights w).w x := by
  simp [productWeights,Fin.prod_univ_add,padWeights,padPoint,oneWeights,unitWeights]
lemma pad_weight0 {k j:ℕ} (w:Fin k→Weights ℤ) (x:Fin k→ℤ) :
    (productWeights (padWeights j w)).w0 (padPoint j x)=(productWeights w).w0 x := by
  simp [productWeights,Fin.prod_univ_add,padWeights,padPoint,oneWeights,unitWeights]
lemma pad_weight1 {k j:ℕ} (w:Fin k→Weights ℤ) (x:Fin k→ℤ) :
    (productWeights (padWeights j w)).w1 (padPoint j x)=(productWeights w).w1 x := by
  simp [productWeights,Fin.prod_univ_add,padWeights,padPoint,oneWeights,unitWeights]

lemma pad_map {k j:ℕ} (m:Fin k→ℤ→ℝ≥0) :
    (Measure.pi (fun i=>atomic (m i))).map (padPoint j) =
      Measure.pi (fun i=>atomic (padMass j m i)) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)]
  by_cases hy:∃ x,padPoint j x=y
  · obtain ⟨x,rfl⟩:=hy
    rw [show padPoint j ⁻¹' {padPoint j x}={x} by
      ext z; simp only [Set.mem_preimage,Set.mem_singleton_iff]; exact (pad_injective j).eq_iff,
      pad_product]
  · have hpre : padPoint j ⁻¹' {y}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx; exact hy ⟨x,hx⟩
    rw [hpre,measure_empty,product_atom_single]
    have hn : ∃ i:Fin j,y (Fin.natAdd k i)≠0 := by
      by_contra! h
      apply hy
      refine ⟨truncPoint (j:=j) y,?_⟩
      funext i
      refine Fin.addCases (fun l=>?_) (fun r=>?_) i
      · simp [padPoint,truncPoint]
      · simp [padPoint,h]
    obtain ⟨i,hi⟩:=hn
    rw [Fin.prod_univ_add]
    have H : (∏ i:Fin j,(padMass j m (Fin.natAdd k i) (y (Fin.natAdd k i)):ℝ≥0∞))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [padMass,unitMass,hi]
    rw [H,mul_zero]

set_option maxHeartbeats 1200000 in
lemma pad_L {k j:ℕ} (m:Fin k→ℤ→ℝ≥0) (d:ℝ) (g:(Fin (k+j)→ℤ)→ℝ≥0) :
    L d (Measure.pi (fun i=>atomic (padMass j m i))) g =
      L d (Measure.pi (fun i=>atomic (m i))) (g ∘ padPoint j) := by
  rw [←pad_map,L_real,L_real]
  have hEmb : MeasurableEmbedding (padPoint (k:=k) j) :=
    ⟨pad_injective j,measurable_of_countable _,fun E hE=>(E.image (padPoint j)).to_countable.measurableSet⟩
  exact hEmb.eLpNorm_map_measure

lemma pad_Holds {p:Params} {k j:ℕ} {m:Fin k→ℤ→ℝ≥0} {w:Fin k→Weights ℤ}
    (h:Holds p (Measure.pi (fun i=>atomic (padMass j m i))) (productWeights (padWeights j w))) :
    Holds p (Measure.pi (fun i=>atomic (m i))) (productWeights w) := by
  obtain ⟨A,hA⟩:=h
  refine ⟨A,?_⟩
  intro f hf H0 H1 h0 h1 b0 b1
  let g := f ∘ truncPoint (j:=j)
  have he0 : mulF (productWeights (padWeights j w)).w0 g ∘ padPoint j = mulF (productWeights w).w0 f := by
    funext x; simp [Function.comp_def,g,mulF,pad_weight0,trunc_pad]
  have he1 : mulF (productWeights (padWeights j w)).w1 g ∘ padPoint j = mulF (productWeights w).w1 f := by
    funext x; simp [Function.comp_def,g,mulF,pad_weight1,trunc_pad]
  have heT : mulF (productWeights (padWeights j w)).w g ∘ padPoint j = mulF (productWeights w).w f := by
    funext x; simp [Function.comp_def,g,mulF,pad_weightT,trunc_pad]
  have H := hA g (measurable_of_countable g) H0 H1 h0 h1
    (by unfold Bound at *; rw [pad_L,he0]; exact b0)
    (by unfold Bound at *; rw [pad_L,he1]; exact b1)
  unfold Bound at *
  rwa [pad_L,heT] at H

lemma pad_hyp {p:Params} {k j:ℕ} {s:Fin k→ℝ} {m:Fin k→ℤ→ℝ≥0} {w:Fin k→Weights ℤ}
    (h:∀ i, L (s i) (atomic (m i)) (B p (w i))<∞ ∧
      ∃ M:ℝ≥0,∀ l:ℤ,atomic (m i) (shell (w i) l)≤(M:ℝ≥0∞)) :
    ProductHyp p k (k+j) s (fun i=>atomic (padMass j m i)) (padWeights j w) := by
  constructor
  · intro i
    refine Fin.addCases (fun l=>?_) (fun r=>?_) i
    · intro hi
      simpa [padMass,padWeights] using h l
    · intro hi
      have hh : k ≤ (Fin.natAdd k r).val := by simp
      omega
  · intro i
    refine Fin.addCases (fun l=>?_) (fun r=>?_) i
    · intro hi
      have hh : (Fin.castAdd j l).val<k := l.isLt
      omega
    · intro hi
      have eq : B p oneWeights=(fun _=>1) := by funext x; simp [B,oneWeights,unitWeights]
      simpa [padMass,padWeights,eq] using one_unit_integrable p.dq_nonneg

lemma special_of_fixed {p:Params} {k n:ℕ} {s:Fin k→ℝ} (hkn:k≤n)
    (h:UniversalAt p k n s) : SpecialUniversal p k s := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hkn
  intro m w hm
  have H := h (fun _=>ℤ) (fun _=>inferInstance)
    (fun i=>atomic (padMass j m i)) (fun _=>inferInstance) (padWeights j w) (pad_hyp hm)
  exact pad_Holds H

theorem fixed_product_necessity {p:Params} {k n:ℕ} {s:Fin k→ℝ} (hkn:k≤n)
    (hs:∀ i,0≤s i) (h:UniversalAt p k n s) : Region p k s :=
  special_necessity hs (special_of_fixed hkn h)

theorem fixed_product_iff (prior:LarssonSufficiency) (p:Params) (k n:ℕ) (hkn:k≤n)
    (s:Fin k→ℝ) (hs:∀ i,0≤s i) : UniversalAt p k n s ↔ Region p k s :=
  ⟨fixed_product_necessity hkn hs,fun hr=>prior p k s hs hr n hkn⟩
end
end Carlson
