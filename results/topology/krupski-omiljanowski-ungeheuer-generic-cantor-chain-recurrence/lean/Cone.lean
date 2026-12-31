import ClopenApprox
open scoped Topology
open Set Metric Filter Function TopologicalSpace
namespace KOU
noncomputable section
universe u

abbrev UnitI := Icc (0:ℝ) 1
instance : CompactSpace UnitI := isCompact_iff_compactSpace.mp isCompact_Icc
instance : Nonempty UnitI := ⟨⟨0,by norm_num⟩⟩

/-- An actual quotient presentation of the cone, collapsing exactly A×{0}.
    Compactness and the Hausdorff property ensure the map is quotient. -/
structure ConePresentation (A T : Type u) [TopologicalSpace A] [TopologicalSpace T] where
  q : C(A×UnitI,T)
  surj : Function.Surjective q
  fibers : ∀ a b, q a=q b ↔ a=b ∨ ((a.2:ℝ)=0 ∧ (b.2:ℝ)=0)

variable {A T : Type u} [MetricSpace A] [MetricSpace T]

theorem ConePresentation.quotient [CompactSpace A] (Q : ConePresentation A T) :
    Topology.IsQuotientMap Q.q :=
  Topology.IsQuotientMap.of_surjective_continuous Q.surj Q.q.continuous

/-- The prior elementary fact cited in KOU Th.5.1: the cone over a nonempty
    finite discrete space is a finite polyhedron (a finite star-shaped tree).
    The actual cone condition is explicit, never an arbitrary compactum. -/
def FiniteConePolyPrior : Prop :=
  ∀ (A : Type u) [MetricSpace A] [Finite A] [Nonempty A] (T : Type u) [MetricSpace T]
    (Q : ConePresentation A T), FinitePolyhedron T

theorem unitI_near (t : UnitI) {δ : ℝ} (hδ : 0<δ) : ∃ s : UnitI, s≠t ∧ dist s t<δ := by
  by_cases ht : 0<(t:ℝ)
  · let d := min ((t:ℝ)/2) (δ/2)
    have hd : 0<d := by unfold d; positivity
    have hdt : d≤(t:ℝ)/2 := min_le_left _ _
    have hdd : d≤δ/2 := min_le_right _ _
    let s : UnitI := ⟨(t:ℝ)-d,⟨by linarith,by linarith [t.property.2]⟩⟩
    refine ⟨s,?_,?_⟩
    · intro he
      have hh := congrArg Subtype.val he
      change (t:ℝ)-d=(t:ℝ) at hh
      linarith
    · change dist ((t:ℝ)-d) (t:ℝ)<δ
      rw [Real.dist_eq,show (t:ℝ)-d-(t:ℝ)= -d by ring,abs_neg,abs_of_pos hd]
      linarith
  · have ht0 : (t:ℝ)=0 := le_antisymm (le_of_not_gt ht) t.property.1
    let d := min (1/2:ℝ) (δ/2)
    have hd : 0<d := by unfold d; positivity
    have hd1 : d≤1/2 := min_le_left _ _
    have hdδ : d≤δ/2 := min_le_right _ _
    let s : UnitI := ⟨d,⟨hd.le,by linarith⟩⟩
    refine ⟨s,?_,?_⟩
    · intro he
      have hh := congrArg Subtype.val he
      change d=(t:ℝ) at hh
      linarith
    · change dist d (t:ℝ)<δ
      rw [ht0,Real.dist_eq,sub_zero,abs_of_pos hd]
      linarith

theorem cone_perfect (Q : ConePresentation A T) : PerfectSpace T := by
  constructor
  apply preperfect_of_dist
  intro x _ ε hε
  obtain ⟨⟨a,t⟩,hxt⟩ := Q.surj x
  let ray : UnitI→T := fun s => Q.q (a,s)
  have hc : Continuous ray := Q.q.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  obtain ⟨s,hs,hst⟩ := unitI_near t hδ
  refine ⟨ray s,mem_univ _,?_,?_⟩
  · intro h
    have he : Q.q (a,s)=Q.q (a,t) := h.trans hxt.symm
    rcases (Q.fibers _ _).mp he with he'|he'
    · exact hs (congrArg Prod.snd he')
    · exact hs (Subtype.ext (he'.1.trans he'.2.symm))
  · simpa [ray,hxt] using hd hst

theorem cone_small_poly [CompactSpace A] [Nonempty A] [CompactSpace T] [Nonempty T]
    (hZ : ZeroDim A) (Q : ConePresentation A T) (hStar : FiniteConePolyPrior.{u}) :
    SmallPoly T := by
  classical
  intro δ hδ
  obtain ⟨ε,hε,hqc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous Q.q.continuous) δ hδ
  obtain ⟨p,hpFin,hpId,hpClose⟩ := finite_clopen_retraction hZ hε
  let ψ : A×UnitI→T := fun b => Q.q (p b.1,b.2)
  have hψ : Continuous ψ := Q.q.continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
  let rr (x : T) : T := ψ (Classical.choose (Q.surj x))
  have hre (b : A×UnitI) : rr (Q.q b)=ψ b := by
    have he := Classical.choose_spec (Q.surj (Q.q b))
    rcases (Q.fibers _ _).mp he with h|h
    · unfold rr; rw [h]
    · apply (Q.fibers _ _).mpr
      exact Or.inr h
  have hrcont : Continuous rr := Q.quotient.continuous_iff.mpr (hψ.congr (fun b => (hre b).symm))
  have hrid (x : T) : rr (rr x)=rr x := by
    obtain ⟨b,rfl⟩ := Q.surj x
    calc
      rr (rr (Q.q b)) = rr (ψ b) := congrArg rr (hre b)
      _ = ψ (p b.1,b.2) := hre (p b.1,b.2)
      _ = ψ b := by simp [ψ,hpId]
      _ = rr (Q.q b) := (hre b).symm
  let S := range rr
  have hS : IsCompact S := isCompact_range hrcont
  have hSn : S.Nonempty := range_nonempty _
  let r : C(T,S) := ⟨fun x => ⟨rr x,mem_range_self x⟩,hrcont.subtype_mk _⟩
  have hfix (x : S) : r x=x := by
    apply Subtype.ext
    obtain ⟨y,hy⟩ := x.property
    change rr (x:T)=x
    rw [← hy,hrid]
  have hclose (x : T) : dist (r x:T) x<δ := by
    obtain ⟨b,rfl⟩ := Q.surj x
    change dist (rr (Q.q b)) (Q.q b)<δ
    rw [hre]
    apply hqc
    change dist (p b.1,b.2) b<ε
    simp [Prod.dist_eq,hpClose b.1,hε]
  let B := range p
  letI : Finite B := hpFin.to_subtype
  letI : Nonempty B := (range_nonempty p).to_subtype
  have hψmem (b : B×UnitI) : Q.q (b.1.val,b.2) ∈ S := by
    obtain ⟨a,ha⟩ := b.1.property
    refine ⟨Q.q (a,b.2),?_⟩
    rw [hre]
    change Q.q (p a,b.2)=Q.q (b.1.val,b.2)
    rw [ha]
  let qS : C(B×UnitI,S) :=
    ⟨fun b => ⟨Q.q (b.1.val,b.2),hψmem b⟩,
      (Q.q.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  have hsu : Function.Surjective qS := by
    intro x
    obtain ⟨y,hy⟩ := x.property
    obtain ⟨b,hb⟩ := Q.surj y
    refine ⟨(⟨p b.1,mem_range_self _⟩,b.2),Subtype.ext ?_⟩
    change Q.q (p b.1,b.2)=x.val
    rw [← hy,← hb,hre]
  have hfib (a b : B×UnitI) :
      qS a=qS b ↔ a=b ∨ ((a.2:ℝ)=0 ∧ (b.2:ℝ)=0) := by
    constructor
    · intro h
      have hh : Q.q (a.1.val,a.2)=Q.q (b.1.val,b.2) := congrArg Subtype.val h
      rcases (Q.fibers _ _).mp hh with e|e
      · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun w : A×UnitI => w.2) e))
      · exact Or.inr e
    · intro h
      apply Subtype.ext
      apply (Q.fibers _ _).mpr
      rcases h with rfl|e
      · exact Or.inl rfl
      · exact Or.inr e
  let QS : ConePresentation B S := ⟨qS,hsu,hfib⟩
  exact ⟨S,hS,hSn,cone_perfect QS,hStar B S QS,r,hfix,hclose⟩
end
end KOU
