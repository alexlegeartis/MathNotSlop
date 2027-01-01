import CountField
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Algebra.Ring.Basic
open Set Filter MeasureTheory MvPolynomial
noncomputable section
namespace Stevic
namespace Putnam

local instance finsuppCountable {α β : Type*} [Countable α] [Countable β] [Zero β] :
    Countable (α→₀β) := by
  classical
  let g : (α→₀β) → Finset (α×β) := fun f=>f.support.image (fun i=>(i,f i))
  apply Function.Injective.countable (f:=g)
  intro f h he
  ext i
  have fw (f h : α→₀β) (he : g f=g h) (hf : f i≠0) : f i=h i := by
    have H : (i,f i)∈g f := Finset.mem_image.mpr ⟨i,Finsupp.mem_support_iff.mpr hf,rfl⟩
    rw [he] at H
    obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp H
    have e1 : j=i := congrArg Prod.fst hij
    have e2 : h j=f i := congrArg Prod.snd hij
    rwa [e1,eq_comm] at e2
  by_cases hf : f i=0
  · by_cases hh : h i=0
    · rw [hf,hh]
    · exact (fw h f he.symm hh).symm
  · exact fw f h he hf

local instance polyCountable {σ K : Type*} [Countable σ] [Countable K] [CommSemiring K] :
    Countable (MvPolynomial σ K) := by
  exact (AddMonoidAlgebra.coeff_injective : Function.Injective (AddMonoidAlgebra.coeff : MvPolynomial σ K→((σ→₀ℕ)→₀K))).countable

-- Mityagin, arXiv:1512.07276v1 p.1 Prop.0, whose special case
-- for nonzero real polynomials is the usual polynomial-null lemma.
def PolyNull : Prop := ∀ (σ : Type) [Fintype σ] (P : MvPolynomial σ ℝ),
  P≠0 → volume {u : σ→ℝ | MvPolynomial.eval u P=0}=0

lemma continuous_poly {σ : Type*} (P : MvPolynomial σ ℝ) :
    Continuous (fun u : σ→ℝ=>MvPolynomial.eval u P) := by
  continuity

variable {K : Type} [Field K] [Countable K] [Algebra K ℝ] {σ : Type} [Fintype σ]

theorem good_eq :
    {u : σ→ℝ | AlgebraicIndependent K u} =
    ⋂ P : {P : MvPolynomial σ K // P≠0}, {u | MvPolynomial.aeval u P.1≠0} := by
  ext u
  simp only [mem_setOf_eq,mem_iInter]
  rw [algebraicIndependent_iff]
  constructor
  · intro h p e
    exact p.2 (h _ e)
  · intro h p ep
    by_contra hp
    exact h ⟨p,hp⟩ ep

theorem good_gdelta : IsGδ {u : σ→ℝ | AlgebraicIndependent K u} := by
  rw [good_eq]
  apply IsGδ.iInter_of_isOpen
  intro P
  have h : Continuous (fun u : σ→ℝ=>MvPolynomial.aeval u P.1) := by
    simp only [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq_eval_map]
    exact continuous_poly _
  exact isOpen_ne_fun h continuous_const

theorem good_ae (H : PolyNull) : ∀ᵐ u : σ→ℝ, AlgebraicIndependent K u := by
  have h (P : {P : MvPolynomial σ K // P≠0}) :
      ∀ᵐ u : σ→ℝ, MvPolynomial.aeval u P.1≠0 := by
    rw [ae_iff]
    simp only [not_not,MvPolynomial.aeval_def,MvPolynomial.eval₂_eq_eval_map]
    apply H σ _
    intro e
    apply P.2
    exact (MvPolynomial.map_injective (algebraMap K ℝ) (algebraMap K ℝ).injective) (by rwa [map_zero])
  filter_upwards [ae_all_iff.mpr h] with u hu
  rw [algebraicIndependent_iff]
  intro P hp
  by_contra hn
  exact hu ⟨P,hn⟩ hp

theorem good_dense (H : PolyNull) : Dense {u : σ→ℝ | AlgebraicIndependent K u} :=
  Measure.dense_of_ae (good_ae H)

end Putnam
end Stevic
