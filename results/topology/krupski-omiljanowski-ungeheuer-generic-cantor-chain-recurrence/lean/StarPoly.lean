import Cone
open scoped Topology BigOperators
open Set Metric Filter Function TopologicalSpace Finset
namespace KOU
noncomputable section
universe u v w

def starFaces (n : ℕ) : Set (Finset (Fin (n+1))) :=
  {s | ∃ i : Fin n, s⊆{0,i.succ}}

def bary (n : ℕ) (i : Fin n) (t : UnitI) : Fin (n+1)→ℝ :=
  Fin.cases (1-(t:ℝ)) (fun j => if i=j then (t:ℝ) else 0)

theorem bary_zero (n : ℕ) (i : Fin n) (t : UnitI) : bary n i t 0 = 1-(t:ℝ) := rfl
theorem bary_succ (n : ℕ) (i j : Fin n) (t : UnitI) :
    bary n i t j.succ = if i=j then (t:ℝ) else 0 := rfl

theorem bary_in_realization (n : ℕ) (i : Fin n) (t : UnitI) :
    bary n i t ∈ Realization (n+1) (starFaces n) := by
  classical
  refine ⟨?_,?_,{0,i.succ},⟨i,Finset.Subset.rfl⟩,?_⟩
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [bary_zero]; linarith [t.property.2]
    · rw [bary_succ]
      split
      · exact t.property.1
      · norm_num
  · rw [Fin.sum_univ_succ,bary_zero]
    simp [bary_succ]
  · intro j hj
    revert hj
    refine Fin.cases ?_ (fun k => ?_) j <;> intro hh
    · exact False.elim (hh (by simp))
    · rw [bary_succ]
      by_cases e : i=k
      · exact False.elim (hh (by simp [e]))
      · simp [e]

def starParam (n : ℕ) (b : Fin n×UnitI) : Realization (n+1) (starFaces n) :=
  ⟨bary n b.1 b.2,bary_in_realization _ _ _⟩

theorem starParam_cont (n : ℕ) : Continuous (starParam n) := by
  unfold starParam
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [bary_zero]
    exact continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  · simp only [bary_succ]
    have he : (fun b : Fin n×UnitI => if b.1=k then (b.2:ℝ) else 0) =
        (fun b => (if b.1=k then (1:ℝ) else 0)*(b.2:ℝ)) := by
      funext b; split <;> simp [*]
    rw [he]
    have hc : Continuous (fun j : Fin n => if j=k then (1:ℝ) else 0) := continuous_of_discreteTopology
    have ht : Continuous (fun b : Fin n×UnitI => (b.2:ℝ)) := continuous_subtype_val.comp continuous_snd
    exact (hc.comp continuous_fst).mul ht

theorem starParam_surj (n : ℕ) : Surjective (starParam n) := by
  classical
  intro x
  obtain ⟨hnon,hSum,F,⟨i,hi⟩,hF⟩ := x.property
  have hz (j : Fin n) (hji : j≠i) : x.val j.succ=0 := by
    apply hF
    intro hm
    have hh := hi hm
    simp [hji,Fin.succ_ne_zero] at hh
  have hsum' : x.val 0 + x.val i.succ=1 := by
    rw [Fin.sum_univ_succ] at hSum
    have he : (∑ j : Fin n, x.val j.succ)=x.val i.succ := by
      rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)]
    linarith
  let t : UnitI := ⟨x.val i.succ,⟨hnon _,by linarith [hnon (0:Fin (n+1))]⟩⟩
  refine ⟨(i,t),Subtype.ext ?_⟩
  funext j
  change bary n i t j=x.val j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [bary_zero]
    change 1-x.val i.succ=x.val 0
    linarith
  · rw [bary_succ]
    by_cases h : i=k
    · subst k
      simp [t]
    · rw [if_neg h,hz k (Ne.symm h)]

theorem starParam_fibers (n : ℕ) (a b : Fin n×UnitI) :
    starParam n a=starParam n b ↔ a=b ∨ ((a.2:ℝ)=0 ∧ (b.2:ℝ)=0) := by
  constructor
  · intro h
    have h0 := congrArg (fun z : Realization (n+1) (starFaces n) => z.val 0) h
    change 1-(a.2:ℝ)=1-(b.2:ℝ) at h0
    have he : (a.2:ℝ)=(b.2:ℝ) := by linarith
    by_cases ht : (a.2:ℝ)=0
    · exact Or.inr ⟨ht,he.symm.trans ht⟩
    · left
      apply Prod.ext
      · by_contra hn
        have h1 := congrArg (fun z : Realization (n+1) (starFaces n) => z.val a.1.succ) h
        change bary n a.1 a.2 a.1.succ=bary n b.1 b.2 a.1.succ at h1
        simp [bary_succ,Ne.symm hn] at h1
        exact ht (by simpa using congrArg Subtype.val h1)
      · exact Subtype.ext he
  · rintro (rfl|⟨h1,h2⟩)
    · rfl
    · apply Subtype.ext
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · change bary n a.1 a.2 0=bary n b.1 b.2 0
        simp [bary_zero,h1,h2]
      · change bary n a.1 a.2 k.succ=bary n b.1 b.2 k.succ
        simp [bary_succ,h1,h2]

/-- Two continuous surjections from the same compact space with the same fibers
    induce a homeomorphism of their Hausdorff targets. -/
theorem homeo_of_same_fibers {Z : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (q : Z→X) (r : Z→Y)
    (hq : Continuous q) (hr : Continuous r) (hsq : Surjective q) (hsr : Surjective r)
    (hf : ∀ a b, q a=q b ↔ r a=r b) : Nonempty (X ≃ₜ Y) := by
  classical
  let e (x : X) := r (Classical.choose (hsq x))
  have he (z : Z) : e (q z)=r z := (hf _ _).mp (Classical.choose_spec (hsq (q z)))
  have hcs : Continuous e :=
    (Topology.IsQuotientMap.of_surjective_continuous hsq hq).continuous_iff.mpr (hr.congr (fun z => (he z).symm))
  have hei : Injective e := by
    intro a b hab
    obtain ⟨z,rfl⟩ := hsq a
    obtain ⟨w,rfl⟩ := hsq b
    rw [he,he] at hab
    exact (hf _ _).mpr hab
  have hes : Surjective e := by
    intro y
    obtain ⟨z,rfl⟩ := hsr y
    exact ⟨q z,he z⟩
  letI : CompactSpace X := ⟨by
    rw [← Set.range_eq_univ.mpr hsq]
    exact isCompact_range hq⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective e ⟨hei,hes⟩) hcs⟩

/-- Proves, rather than assumes, that any cone over a finite nonempty metric
    space is a finite polyhedron, in the explicit barycentric model. -/
theorem finite_cone_poly : FiniteConePolyPrior.{u} := by
  classical
  intro A hA hFin hNon T hT Q
  letI := Fintype.ofFinite A
  let n := Fintype.card A
  let e : A ≃ Fin n := Fintype.equivFin A
  let p (x : A×UnitI) : Realization (n+1) (starFaces n) := starParam n (e x.1,x.2)
  have hc : Continuous p := (starParam_cont n).comp (continuous_of_discreteTopology.comp continuous_fst |>.prodMk continuous_snd)
  have hs : Surjective p := by
    intro x
    obtain ⟨⟨i,t⟩,he⟩ := starParam_surj n x
    exact ⟨(e.symm i,t),by simpa [p] using he⟩
  have hf (a b : A×UnitI) : Q.q a=Q.q b ↔ p a=p b := by
    rw [Q.fibers]
    change _ ↔ starParam n (e a.1,a.2)=starParam n (e b.1,b.2)
    rw [starParam_fibers]
    constructor
    · rintro (rfl|h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inl (Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun z : Fin n×UnitI => z.2) h))
      · exact Or.inr h
  refine ⟨n+1,starFaces n,?_,homeo_of_same_fibers Q.q p Q.q.continuous hc Q.surj hs hf⟩
  rintro s ⟨i,hi⟩ t ht
  exact ⟨i,ht.trans hi⟩
end
end KOU
