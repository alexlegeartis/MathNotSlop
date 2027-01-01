import LiftExplicit

namespace Erd980

open Finset Filter Polynomial
open scoped Topology BigOperators

variable {j d : ℕ}

/-- General finite integral polynomial-root test, with Boolean mask. -/
noncomputable def polyPattern (M a X : ℕ) (f : Fin j → ℤ[X]) (mask : Fin j → Bool) : Finset ℕ := by
  classical
  exact (classPrimes M a X).filter (fun p => ∀ i, HasRootMod p (f i) ↔ mask i = true)

def RootIn (L : IntermediateField ℚ ℂ) (f : ℤ[X]) (x : L) : Prop := f.eval₂ (Int.castRingHom L) x = 0

def FixedRoot (L : IntermediateField ℚ ℂ) (f : ℤ[X]) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∃ x : L, RootIn L f x ∧ σ x=x

def AllComplexRootsIn (L : IntermediateField ℚ ℂ) (f : ℤ[X]) : Prop :=
  ∀ x : ℂ, f.eval₂ (Int.castRingHom ℂ) x = 0 → x ∈ L

/-- Ordinary Chebotarev's exact finite polynomial-root-pattern corollary for
arbitrary monic integral polynomials split in a finite Galois extension. It
includes the reduced congruence via a primitive Mth root. No particular least
nonresidue, Kummer relation, lift count or explicit parity result is assumed. -/
def ChebotarevExactPrior : Prop := ∀ (L : IntermediateField ℚ ℂ), FiniteDimensional ℚ L → IsGalois ℚ L →
  ∀ M a j : ℕ, 2≤M → Reduced M a → ∀ ξ : L, IsPrimitiveRoot ξ M →
  ∀ (f : Fin j → ℤ[X]) (mask : Fin j → Bool), (∀ i,(f i).Monic) → (∀ i, AllComplexRootsIn L (f i)) →
    Tendsto (fun X => scale X * ((polyPattern M a X f mask).card : ℝ)) atTop
      (𝓝 ((Nat.card {σ : L ≃ₐ[ℚ] L // σ ξ=ξ^a ∧ ∀ i, FixedRoot L (f i) σ ↔ mask i=true} : ℝ) /
        (Nat.card (L ≃ₐ[ℚ] L):ℝ)))

/-- General finite Galois tower cardinality, an elementary consequence of the
surjective restriction homomorphism and uniform fibers (or degree multiplication). -/
def GaloisTowerCardPrior : Prop := ∀ (F L : IntermediateField ℚ ℂ) (hFL : F≤L),
  FiniteDimensional ℚ L → IsGalois ℚ L → IsGalois ℚ F → ∀ τ : F ≃ₐ[ℚ] F,
  Nat.card {σ : L ≃ₐ[ℚ] L // ∀ x : F, σ (IntermediateField.inclusion hFL x) = IntermediateField.inclusion hFL (τ x)} *
    Nat.card (F ≃ₐ[ℚ] F) = Nat.card (L ≃ₐ[ℚ] L)

lemma powerPoly_root_field (L : IntermediateField ℚ ℂ) (d m : ℕ) (x : L) :
    RootIn L (powerPoly d m) x ↔ x^d = (m:L) := by
  simp only [RootIn,powerPoly,eval₂_sub,eval₂_pow,eval₂_X,map_natCast,eval₂_natCast,sub_eq_zero]

lemma powerPoly_root_complex (d m : ℕ) (x : ℂ) :
    (powerPoly d m).eval₂ (Int.castRingHom ℂ) x=0 ↔ x^d=(m:ℂ) := by
  simp only [powerPoly,eval₂_sub,eval₂_pow,eval₂_X,map_natCast,eval₂_natCast,sub_eq_zero]

lemma roots_in_radField (F : IntermediateField ℚ ℂ) [NeZero d] {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime)
    {ζ : F} (hζ : IsPrimitiveRoot ζ d) (i : Fin j) :
    AllComplexRootsIn (radField F d (fun i => (q i:ℚ))) (powerPoly d (q i)) := by
  intro x hx
  rw [powerPoly_root_complex] at hx
  have hz : IsPrimitiveRoot (ζ:ℂ) d := hζ.map_of_injective (algebraMap F ℂ).injective
  have hβ : positiveRoot (q i:ℚ) d^d=(q i:ℂ) := by simpa using positiveRoot_pow (by exact_mod_cast (hq i).pos : (0:ℚ)<q i) (NeZero.ne d)
  have he : (x/positiveRoot (q i:ℚ) d)^d=1 := by
    rw [div_pow,hx,hβ,div_self (by exact_mod_cast (hq i).ne_zero)]
  obtain ⟨k,hk,hpow⟩ := hz.eq_pow_of_pow_eq_one he
  have hx' : x = (ζ:ℂ)^k * positiveRoot (q i:ℚ) d := by
    rw [hpow,div_mul_cancel₀ _ (positiveRoot_ne_zero (by exact_mod_cast (hq i).pos) d)]
  rw [hx']
  exact mul_mem (pow_mem (rad_base_le F d _ ζ.property) _) (rad_mem F d _ i)

/-- At a lift fixing ζ_d, fixed-root of X^d−q_i is equivalent to its i-th
exponent being zero; the entire set of roots is ζ_d^v times the radical. -/
lemma fixed_root_iff_zero (F : IntermediateField ℚ ℂ) [NeZero d] {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime)
    {ζ : F} (hζ : IsPrimitiveRoot ζ d)
    {σ : radField F d (fun i => (q i:ℚ)) ≃ₐ[ℚ] radField F d (fun i => (q i:ℚ))}
    (hfix : σ (baseIncl F d (fun i => (q i:ℚ)) ζ)=baseIncl F d (fun i => (q i:ℚ)) ζ)
    {t : Fin j → ZMod d} (ht : ActsBy F d (fun i => (q i:ℚ)) ζ σ t) (i : Fin j) :
    FixedRoot (radField F d (fun i => (q i:ℚ))) (powerPoly d (q i)) σ ↔ t i = 0 := by
  let r : Fin j → ℚ := fun i => (q i:ℚ)
  let L := radField F d r
  let z : L := baseIncl F d r ζ
  have hz : IsPrimitiveRoot z d := hζ.map_of_injective (baseIncl F d r).injective
  have hr : ∀ i,0<r i := fun i => by change (0:ℚ)<(q i:ℚ); exact_mod_cast (hq i).pos
  have hβ : radical F d r i^d = (q i:L) := by simpa [r] using radical_pow F (NeZero.ne d) r hr i
  have hβ0 := radical_ne_zero F d r hr i
  constructor
  · rintro ⟨x,hx,hσx⟩
    have hp := (powerPoly_root_field L d (q i) x).mp hx
    have he : (x/radical F d r i)^d=1 := by
      rw [div_pow,hp,hβ,div_self (by exact_mod_cast (hq i).ne_zero)]
    obtain ⟨k,hk,hpow⟩ := hz.eq_pow_of_pow_eq_one he
    have hx' : x=z^k*radical F d r i := by rw [hpow,div_mul_cancel₀ _ hβ0]
    rw [hx',map_mul,map_pow,hfix] at hσx
    have hσβ : σ (radical F d r i) = radical F d r i := mul_left_cancel₀ (pow_ne_zero _ (hz.ne_zero (NeZero.ne d))) hσx
    have heq : z^((t i).val)=1 := by
      have hh := (ht i).symm.trans hσβ
      change z^((t i).val)*radical F d r i=radical F d r i at hh
      exact mul_right_cancel₀ hβ0 (hh.trans (one_mul _).symm)
    exact ZMod.val_injective d (by simpa using hz.pow_inj (ZMod.val_lt (t i)) (NeZero.pos d) (by simpa using heq))
  · intro h
    refine ⟨radical F d r i,(powerPoly_root_field L d _ _).mpr hβ,?_⟩
    simpa [h] using ht i

end Erd980
