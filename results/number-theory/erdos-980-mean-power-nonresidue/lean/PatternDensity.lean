import FrobeniusPrior

namespace Erd980

open Finset Filter Polynomial
open scoped Topology BigOperators

variable {j d : ℕ}

/-- Actual finite power-residue pattern. -/
noncomputable def powerPattern (M a d X : ℕ) (q : Fin j → ℕ) (mask : Fin j → Bool) : Finset ℕ := by
  classical
  exact (classPrimes M a X).filter (fun p => ∀ i, Residue d p (q i) ↔ mask i=true)

lemma powerPattern_poly (M a d X : ℕ) (q : Fin j → ℕ) (mask : Fin j → Bool) :
    powerPattern M a d X q mask = polyPattern M a X (fun i => powerPoly d (q i)) mask := by
  classical
  ext p
  simp [powerPattern,polyPattern,root_power_iff]

noncomputable def patternDensity (M a d : ℕ) (q : Fin j → ℕ) (mask : Fin j → Bool) : ℝ :=
  (Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t ∧ ∀ i, t i=0 ↔ mask i=true} : ℝ) /
    ((Nat.totient M:ℝ) * (Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t}:ℝ))

/-- Independently classical inputs, each explicitly typed above for general fields,
polynomials, or squarefree rational discriminants; none states the target density. -/
structure AlgebraPriors : Prop where
  kummer : KummerDualityPrior
  normal : SplittingFieldPrior
  lift : GaloisLiftPrior
  towerCard : GaloisTowerCardPrior
  conductor : QuadraticConductorPrior
  character : QuadraticActionPrior
  chebotarev : ChebotarevExactPrior

/-- Exact finite-pattern density (2) in the source, over all primes, with all
composite-exponent quadratic obstructions and exact lift-vector cardinality. -/
theorem exact_pattern_density (P : AlgebraPriors) {M a d : ℕ} (hM : 2≤M) (ha : Reduced M a)
    (hd : 1<d) (hdM : d∣M) (hda : d∣a-1) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime)
    (hinj : Function.Injective q) (mask : Fin j → Bool) :
    Tendsto (fun X => scale X * ((powerPattern M a d X q mask).card:ℝ)) atTop
      (𝓝 (patternDensity M a d q mask)) ∧
    Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t} * relationCount M d q = d^j := by
  classical
  letI : NeZero M := ⟨by omega⟩
  letI : NeZero d := ⟨by omega⟩
  let ξ := canonicalXi M
  have hξ : IsPrimitiveRoot ξ M := canonicalXi_primitive (NeZero.ne M)
  let F := cyclo ξ
  letI : FiniteDimensional ℚ F := cyclo_finite hξ
  letI : IsAbelianGalois ℚ F := cyclo_abelian hξ
  let r : Fin j → ℚ := fun i => (q i:ℚ)
  have hr : ∀ i,0<r i := fun i => by change (0:ℚ)<(q i:ℚ); exact_mod_cast (hq i).pos
  obtain ⟨τ,hτ⟩ := cyclo_tau_exists hξ ha.2.2
  obtain ⟨ζ,hζ,hτζ⟩ := fixed_divisor_root hξ ha.1 hdM hda hτ
  let L := radField F d r
  obtain ⟨hfin,hgal⟩ := P.normal F inferInstance inferInstance d j (by omega) r hr ζ hζ
  letI : FiniteDimensional ℚ L := hfin
  letI : IsGalois ℚ L := hgal
  obtain ⟨σ0,hσ0⟩ := actual_lift_exists P.lift F d r hfin hgal inferInstance τ
  obtain ⟨t0,ht0⟩ := actsBy_exists F r hr hζ σ0
  obtain ⟨equiv,hact,hcount⟩ := explicit_lift_equiv P.kummer P.conductor P.character ha hξ hq hinj hζ hτ hτζ hσ0 ht0
  refine ⟨?_,hcount⟩
  let ξL : L := baseIncl F d r ⟨ξ,cyclo_root_mem ξ⟩
  have hξL : IsPrimitiveRoot ξL M := (cyclo_primitive hξ).map_of_injective (baseIncl F d r).injective
  have hD := P.chebotarev L hfin hgal M a j hM ha ξL hξL (fun i => powerPoly d (q i)) mask
      (fun i => powerPoly_monic d (q i) (NeZero.ne d)) (fun i => roots_in_radField F hq hζ i)
  have hden := P.towerCard F L (rad_base_le F d r) hfin hgal inferInstance τ
  change Nat.card (Lifts F r d τ) * Nat.card (F ≃ₐ[ℚ] F) = Nat.card (L ≃ₐ[ℚ] L) at hden
  rw [Nat.card_congr equiv,cyclo_aut_card hξ] at hden
  let RootTest := fun σ : L ≃ₐ[ℚ] L => ∀ i, FixedRoot L (powerPoly d (q i)) σ ↔ mask i=true
  let VecTest := fun t : Fin j → ZMod d => ∀ i, t i=0 ↔ mask i=true
  let LiftPred := IsLift F d r τ
  let AcceptPred := AcceptVector M a d q
  have hgen : ∀ σ : L ≃ₐ[ℚ] L, σ ξL=ξL^a ↔ LiftPred σ := fun σ =>
    (lift_iff_on_cyclo_generator (M:=M) τ hτ r σ).symm
  have hTest : ∀ σ : Lifts F r d τ, RootTest σ.val ↔ VecTest (equiv σ).val := by
    intro σ
    have hfix : σ.val (baseIncl F d r ζ)=baseIncl F d r ζ := by
      rw [σ.property ζ,hτζ]
    constructor
    · intro h i
      exact (fixed_root_iff_zero F hq hζ hfix (hact σ) i).symm.trans (h i)
    · intro h i
      exact (fixed_root_iff_zero F hq hζ hfix (hact σ) i).trans (h i)
  let E0 : {σ : L ≃ₐ[ℚ] L // σ ξL = ξL^a ∧ RootTest σ} ≃
      {σ : L ≃ₐ[ℚ] L // LiftPred σ ∧ RootTest σ} := Equiv.subtypeEquivRight (fun σ => and_congr_left' (hgen σ))
  let E1 := (Equiv.subtypeSubtypeEquivSubtypeInter LiftPred RootTest).symm
  let E2 : {σ : Lifts F r d τ // RootTest σ.val} ≃ {t : {t : Fin j → ZMod d // AcceptPred t} // VecTest t.val} := Equiv.subtypeEquiv equiv (fun σ => hTest σ)
  let E3 := Equiv.subtypeSubtypeEquivSubtypeInter AcceptPred VecTest
  have hnum := Nat.card_congr (E0.trans (E1.trans (E2.trans E3)))
  change Nat.card {σ : L ≃ₐ[ℚ] L // σ ξL=ξL^a ∧ ∀ i, FixedRoot L (powerPoly d (q i)) σ ↔ mask i=true} =
    Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t ∧ ∀ i, t i=0 ↔ mask i=true} at hnum
  rw [hnum,← hden,Nat.cast_mul,mul_comm (Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t}:ℝ)] at hD
  exact hD.congr (fun X => by rw [powerPattern_poly])

end Erd980
