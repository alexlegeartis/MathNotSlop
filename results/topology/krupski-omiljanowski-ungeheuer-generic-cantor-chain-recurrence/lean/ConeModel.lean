import StarPoly
open scoped Topology
open Set Metric Filter Function
namespace KOU
noncomputable section
universe u
variable (A : Type u) [MetricSpace A] [CompactSpace A] [Nonempty A]

def distanceFunction (a : A) : C(A,ℝ) :=
  ⟨dist a,continuous_const.dist continuous_id⟩

theorem distanceFunction_cont : Continuous (distanceFunction A) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.mk_one
  intro a b
  apply (ContinuousMap.dist_le_iff_of_nonempty).2
  intro x
  exact dist_dist_dist_le_left a b x

/-- Concrete compact metric cone model, in ℝ × C(A,ℝ):
    (a,t) ↦ (t,t·dist(a,·)). Exactly the bottom is collapsed. -/
def coneRaw (b : A×UnitI) : ℝ × C(A,ℝ) :=
  (b.2,(b.2:ℝ) • distanceFunction A b.1)

theorem coneRaw_cont : Continuous (coneRaw A) :=
  (continuous_subtype_val.comp continuous_snd).prodMk
    ((continuous_subtype_val.comp continuous_snd).smul ((distanceFunction_cont A).comp continuous_fst))

abbrev ConeModel := range (coneRaw A)
instance : CompactSpace (ConeModel A) := isCompact_iff_compactSpace.mp (isCompact_range (coneRaw_cont A))
instance : Nonempty (ConeModel A) := (range_nonempty (coneRaw A)).to_subtype

def coneMap : C(A×UnitI,ConeModel A) :=
  ⟨fun b => ⟨coneRaw A b,mem_range_self b⟩,(coneRaw_cont A).subtype_mk _⟩

theorem coneMap_surj : Surjective (coneMap A) := by
  intro y
  obtain ⟨x,hx⟩ := y.property
  exact ⟨x,Subtype.ext hx⟩

theorem coneMap_fibers (a b : A×UnitI) :
    coneMap A a=coneMap A b ↔ a=b ∨ ((a.2:ℝ)=0 ∧ (b.2:ℝ)=0) := by
  constructor
  · intro h
    have H : coneRaw A a=coneRaw A b := congrArg Subtype.val h
    have Ht : (a.2:ℝ)=(b.2:ℝ) := congrArg Prod.fst H
    by_cases hz : (a.2:ℝ)=0
    · exact Or.inr ⟨hz,Ht.symm.trans hz⟩
    · left
      apply Prod.ext
      · have Hd := congrArg (fun z : ℝ×C(A,ℝ) => z.2 a.1) H
        change ((a.2:ℝ) • distanceFunction A a.1) a.1 =
          ((b.2:ℝ) • distanceFunction A b.1) a.1 at Hd
        simp [ContinuousMap.smul_apply,distanceFunction,← Ht] at Hd
        exact (Hd.resolve_left (fun h => hz (by simpa using congrArg Subtype.val h))).symm
      · exact Subtype.ext Ht
  · rintro (rfl|⟨h1,h2⟩)
    · rfl
    · apply Subtype.ext
      change coneRaw A a=coneRaw A b
      simp [coneRaw,h1,h2]

def actualConePresentation : ConePresentation A (ConeModel A) :=
  ⟨coneMap A,coneMap_surj A,coneMap_fibers A⟩

/-- The cone model is the genuine quotient for every compact metrizable base. -/
theorem coneMap_quotient : Topology.IsQuotientMap (coneMap A) :=
  (actualConePresentation A).quotient

theorem coneModel_smallPoly (hZ : ZeroDim A) : SmallPoly (ConeModel A) :=
  cone_small_poly hZ (actualConePresentation A) finite_cone_poly

theorem all_cones {T : Type u} [MetricSpace T] [CompactSpace T] [Nonempty T]
    (hZ : ZeroDim A) (Q : ConePresentation A T)
    (hNE : NonemptyCRPrior.{u}) (hClosed : ClosedCRPrior.{u})
    (hUSC : USCPrior.{u}) (hRetr : RetractCRPrior.{u}) (hExt : ANRExtensionPrior.{u})
    (hPoly : PolyANRPrior.{u}) (hZero : ZeroCRPrior.{u}) (hCantor : CantorPrior.{u}) :
    ∀ᶠ f : C(T,T) in residual C(T,T), Nonempty (CR f ≃ₜ (ℕ→Bool)) :=
  generic_Cantor hNE hClosed hUSC hRetr hExt hPoly hZero hCantor
    (cone_small_poly hZ Q finite_cone_poly)

theorem actual_cones_generic (hZ : ZeroDim A)
    (hNE : NonemptyCRPrior.{u}) (hClosed : ClosedCRPrior.{u})
    (hUSC : USCPrior.{u}) (hRetr : RetractCRPrior.{u}) (hExt : ANRExtensionPrior.{u})
    (hPoly : PolyANRPrior.{u}) (hZero : ZeroCRPrior.{u}) (hCantor : CantorPrior.{u}) :
    ∀ᶠ f : C(ConeModel A,ConeModel A) in residual C(ConeModel A,ConeModel A),
      Nonempty (CR f ≃ₜ (ℕ→Bool)) :=
  all_cones A hZ (actualConePresentation A) hNE hClosed hUSC hRetr hExt hPoly hZero hCantor
end
end KOU
