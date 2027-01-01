import Repair
open Filter Set Topology
namespace FKHyper
noncomputable section

abbrev RSeq := ℕ → ℝ

def realLocus : Submodule ℝ Bounded where
  carrier := {f | ∀ n : ℕ, (f n).im=0}
  zero_mem' := by intro n; simp
  add_mem' := by
    intro f g hf hg n
    change (f n+g n).im=0
    rw [Complex.add_im,hf n,hg n,zero_add]
  smul_mem' := by
    intro c f hf n
    change (c • f n).im = 0
    simp [Complex.smul_im,hf n]

def realHyper (i j : ℕ) : Submodule ℝ Bounded :=
  (hyper i j).restrictScalars ℝ ⊓ realLocus

lemma realLocus_closed : IsClosed (realLocus : Set Bounded) := by
  change IsClosed {f : Bounded | ∀ n : ℕ,(f n).im=0}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n =>
    isClosed_eq (Complex.continuous_im.comp (BoundedContinuousFunction.evalCLM ℂ n).continuous) continuous_const

lemma realHyper_closed (i j : ℕ) : IsClosed (realHyper i j : Set Bounded) :=
  (hyper_closed i j).inter realLocus_closed

instance (i j : ℕ) : CompleteSpace (realHyper i j) :=
  (realHyper_closed i j).isComplete.completeSpace_coe

def realRaw (i j : ℕ) : realHyper i j →ₗ[ℝ] RSeq where
  toFun f n := (f.val n).re
  map_add' f g := by ext n; simp
  map_smul' c f := by ext n; simp

lemma realRaw_inj i j : Function.Injective (realRaw i j) := by
  intro f g h
  apply Subtype.ext
  ext n
  apply Complex.ext
  · exact congrFun h n
  · exact (f.property.2 n).trans (g.property.2 n).symm

def realRawHyper (i j : ℕ) : Submodule ℝ RSeq := LinearMap.range (realRaw i j)

def realRawEquiv (i j : ℕ) : realHyper i j ≃ₗ[ℝ] realRawHyper i j :=
  LinearEquiv.ofInjective (realRaw i j) (realRaw_inj i j)

def HasRealFK (Y : Submodule ℝ RSeq) : Prop :=
  ∃ (X : Type) (_a : AddCommGroup X) (_m : Module ℝ X)
    (_d : MetricSpace X) (_u : IsUniformAddGroup X)
    (_c : CompleteSpace X) (_s : ContinuousSMul ℝ X)
    (_l : LocallyConvexSpace ℝ X) (e : X ≃ₗ[ℝ] Y),
    ∀ n : ℕ, Continuous (fun x : X => (e x).val n)

lemma realRaw_fk (i j : ℕ) : HasRealFK (realRawHyper i j) := by
  refine ⟨realHyper i j,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,realRawEquiv i j,?_⟩
  intro n
  change Continuous (fun f : realHyper i j => (f.val n).re)
  exact Complex.continuous_re.comp
    ((BoundedContinuousFunction.evalCLM ℂ n).continuous.comp continuous_subtype_val)

def RBdd (x : RSeq) : Prop := ∃ C : ℝ, ∀ n, |x n|≤C

lemma realRaw_bdd (i j : ℕ) {x : RSeq} (hx : x∈realRawHyper i j) : RBdd x := by
  obtain ⟨f,rfl⟩ := hx
  refine ⟨‖f.val‖,fun n=>?_⟩
  exact (Complex.abs_re_le_norm _).trans (f.val.norm_coe_le_norm n)

lemma realRaw_mem (i j : ℕ) (f : Bounded) (hf : ∀ n, (f n).im=0) :
    (fun n => (f n).re)∈realRawHyper i j ↔ f∈hyper i j := by
  constructor
  · rintro ⟨g,hg⟩
    have H : g.val=f := by
      ext n
      apply Complex.ext
      · exact congrFun hg n
      · exact (g.property.2 n).trans (hf n).symm
    exact H ▸ g.property.1
  · intro h
    exact ⟨⟨f,⟨h,hf⟩⟩,rfl⟩

lemma realRaw_proper (i j : ℕ) (hij : i≠j) :
    ∃ x : RSeq, RBdd x ∧ x∉realRawHyper i j := by
  let f := indicator i
  have hf : ∀ n : ℕ,(f n).im=0 := by intro n; simp [f]; split_ifs <;> simp
  refine ⟨fun n => (f n).re,⟨‖f‖,fun n => (Complex.abs_re_le_norm _).trans (f.norm_coe_le_norm n)⟩,?_⟩
  rw [realRaw_mem i j f hf]
  intro h
  change gap i j f=0 at h
  exact one_ne_zero ((gap_indicator i j hij).symm.trans h)

lemma realRaw_finite (i j : ℕ) {x : RSeq} (hx : ∀ᶠ n in atTop, x n=0) :
    x∈realRawHyper i j := by
  let y : Seq := fun n => (x n : ℂ)
  have hy : finiteSeq y := hx.mono (by intro n hn; simp [y,hn])
  obtain ⟨f,hf⟩ := raw_surj_bounded
    (bounded_convergent (tendsto_const_nhds.congr' (hy.mono fun _ h => h.symm)))
  have he (n : ℕ) : f n=(x n:ℂ) := congrFun hf n
  have hi : ∀ n,(f n).im=0 := by intro n; rw [he]; simp
  have hj : (fun n => (f n).re)=x := by ext n; rw [he]; simp
  rw [← hj,realRaw_mem i j f hi]
  apply hyper_finite
  change finiteSeq (rawLin f)
  rwa [hf]

def realBit (x : Bits) : RSeq := fun n => if x n then 1 else 0
def realSlice (E : Submodule ℝ RSeq) : Set Bits := {x | realBit x∈E}

lemma realSlice_hyper (i j : ℕ) : realSlice (realRawHyper i j)=slice i j := by
  ext x
  have hi : ∀ n : ℕ, (binary x n).im=0 := by intro n; simp [valBit]; split_ifs <;> simp
  have he : realBit x=(fun n => (binary x n).re) := by ext n; simp [realBit,valBit]; split_ifs <;> simp
  change realBit x∈realRawHyper i j ↔ binary x∈hyper i j
  rw [he,realRaw_mem i j (binary x) hi]

theorem real_counterexample :
    ∃ E : Submodule ℝ RSeq, HasRealFK E ∧
      (∀ x, (∀ᶠ n in atTop, x n=0)→x∈E) ∧ (∀ x∈E,RBdd x) ∧
      (∃ x : RSeq,RBdd x ∧ x∉E) ∧ ¬ IsMeagre (realSlice E) ∧
      ¬ BaireMeasurableSet (realSlice E) := by
  refine ⟨realRawHyper 0 1,realRaw_fk _ _,fun _ h=>realRaw_finite _ _ h,
    fun _ h=>realRaw_bdd _ _ h,realRaw_proper _ _ (by decide),?_,?_⟩
  · rw [realSlice_hyper]
    exact slice_nonmeagre _ _ (by decide)
  · rw [realSlice_hyper,← rawSlice_hyper]
    exact slice_not_baire _ _ (by decide)

end
end FKHyper
