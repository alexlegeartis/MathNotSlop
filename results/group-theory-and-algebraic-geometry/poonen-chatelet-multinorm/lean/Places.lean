import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Order.Filter.IsBounded
import Mathlib.Topology.Algebra.UniformField
import Mathlib.Topology.MetricSpace.Completion

set_option autoImplicit false
noncomputable section
open SeminormedAddGroup IsUniformAddGroup Filter
namespace Chatelet

/- Mathlib.Analysis.Normed.Field.Instances is not compiled in the
   pilot cache. Its public theorem by Michael Stoll, Patrick Massot
   and Anatole Dedecker (2025, Apache 2) has the following proof using
   cached imports, checked here without changing the shared cache. -/
instance localNormedFieldCompletable (F : Type*) [NormedField F] :
    CompletableTopField F where
  nice f hc hn := by
    obtain ⟨δ, δ_pos, hδ⟩ := (disjoint_nhds_zero ..).mp <| disjoint_iff.mpr hn
    have f_bdd : f.IsBoundedUnder (· ≤ ·) (‖·⁻¹‖) :=
      ⟨δ⁻¹, hδ.mono fun y hy ↦ le_inv_of_le_inv₀ δ_pos (by simpa using hy)⟩
    have h₀ : ∀ᶠ y in f, y ≠ 0 := hδ.mono fun y hy ↦ by simpa using δ_pos.trans_le hy
    have : ∀ᶠ p in f ×ˢ f, p.1⁻¹ - p.2⁻¹ = p.1⁻¹ * (p.2 - p.1) * p.2⁻¹ :=
      h₀.prod_mk h₀ |>.mono fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by simp [mul_sub, sub_mul, hx, hy]
    rw [cauchy_iff_tendsto_swapped] at hc
    rw [cauchy_map_iff_tendsto, tendsto_congr' this]
    refine ⟨hc.1, .zero_mul_isBoundedUnder_le ?_ <| tendsto_snd.isBoundedUnder_comp f_bdd⟩
    exact isBoundedUnder_le_mul_tendsto_zero (tendsto_fst.isBoundedUnder_comp f_bdd) hc.2

universe u
variable (K : Type u) [Field K]

/-- Every nontrivial real absolute value (archimedean or nonarchimedean). -/
def NontrivAbs := {v : AbsoluteValue K ℝ // ∃ x:K, x≠0 ∧ v x≠1}

/-- Equivalence of absolute values, by equality of the open unit ball.
For nontrivial absolute values this is the usual equivalence of places. -/
def placeSetoid : Setoid (NontrivAbs K) where
  r a b := ∀ x:K, a.1 x<1 ↔ b.1 x<1
  iseqv := ⟨fun _ _=>Iff.rfl,fun h x=>(h x).symm,
    fun h₁ h₂ x=>(h₁ x).trans (h₂ x)⟩

/-- All places, not a chosen finite subset and not arbitrary embeddings. -/
def Place := Quotient (placeSetoid K)

variable {K}

def placeOf (a:NontrivAbs K):Place K:=Quotient.mk _ a

def representative (v:Place K):NontrivAbs K:=Quotient.out v

lemma representative_mk (v:Place K):placeOf (representative v)=v :=
  Quotient.out_eq v

lemma representative_equiv (a:NontrivAbs K) :
    ∀ x:K,(representative (placeOf a)).1 x<1 ↔ a.1 x<1 := by
  exact Quotient.exact (representative_mk (placeOf a))

/-- Nonarchimedean place (the representative satisfies the ultrametric
triangle inequality). -/
def isFinite (v:Place K):Prop :=
  ∀ x y:K,(representative v).1 (x+y)≤max ((representative v).1 x) ((representative v).1 y)

/-- Type synonym with the norm induced by the selected absolute value. -/
def AtPlace (v:Place K):Type u := K


noncomputable instance atPlaceNorm (v:Place K):NormedField (AtPlace v) :=
  (representative v).1.toNormedField

/-- Actual uniform-space completion at a representative absolute value. -/
def Completion (v:Place K):Type u:=UniformSpace.Completion (AtPlace v)


noncomputable instance completionField (v:Place K):Field (Completion v):=
  inferInstanceAs (Field (UniformSpace.Completion (AtPlace v)))

/-- Actual canonical embedding into the completion. -/
def localMap (v:Place K):K →+* Completion v :=
  UniformSpace.Completion.coeRingHom (α:=AtPlace v)

lemma localMap_injective (v:Place K):Function.Injective (localMap v):=
  (localMap v).injective

instance completionCharZero [CharZero K] (v:Place K):CharZero (Completion v):=
  charZero_of_injective_ringHom (localMap v).injective

#print axioms representative_equiv
#print axioms localMap_injective
end Chatelet
