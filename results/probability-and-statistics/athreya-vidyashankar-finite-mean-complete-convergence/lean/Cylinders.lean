import CountSemantics
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Measure.Trim

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Branching
universe u
variable {Ω:Type u} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

abbrev Coord:=ℕ×ℕ

/-- Finite coordinate cylinder specifying a single value at each of its
coordinates. The usual definition of mutual independence for
discrete random variables is precisely the product-law identity on
every such cylinder. -/
def cylinder (X:ℕ→ℕ→Ω→ℕ) (s:Finset Coord) (a:Coord→ℕ):Set Ω:=
  {ω|∀ p∈s,X p.1 p.2 ω=a p}

structure FiniteIIDArray (A:Offspring) (Ω:Type u) [MeasurableSpace Ω] (μ:Measure Ω) where
  X:ℕ→ℕ→Ω→ℕ
  measurable_X:∀ n i,Measurable (X n i)
  finite_independent:∀ (s:Finset Coord) (a:Coord→ℕ),
    μ (cylinder X s a)=∏ p∈s,A.p (a p)

def futureCylinders (X:ℕ→ℕ→Ω→ℕ) (n:ℕ):Set (Set Ω):=
  {C|∃ (s:Finset Coord) (a:Coord→ℕ),(∀ p∈s,n≤p.1) ∧ C=cylinder X s a}

lemma empty_cylinder (X:ℕ→ℕ→Ω→ℕ) (a:Coord→ℕ):
    cylinder X ∅ a=univ:=by ext ω; simp [cylinder]

lemma future_univ (X:ℕ→ℕ→Ω→ℕ) (n:ℕ):univ∈futureCylinders X n:=by
  refine ⟨∅,fun _=>0,by simp,?_⟩
  symm
  exact empty_cylinder X _

/-- Intersecting compatible finite coordinate specifications joins
their index sets. -/
lemma cylinder_inter (X:ℕ→ℕ→Ω→ℕ) (s t:Finset Coord) (a b:Coord→ℕ)
    (h:∀ p∈s, p∈t→a p=b p):
    cylinder X s a ∩ cylinder X t b =
      cylinder X (s∪t) (fun p=>if p∈s then a p else b p):=by
  ext ω
  simp only [mem_inter_iff,cylinder,mem_setOf_eq,Finset.mem_union]
  constructor
  · rintro ⟨ha,hb⟩ p (hp|hp)
    · simpa [hp] using ha p hp
    · by_cases hs:p∈s
      · simpa [hs] using ha p hs
      · simpa [hs] using hb p hp
  · intro hh
    refine ⟨?_,?_⟩
    · intro p hp
      simpa [hp] using hh p (Or.inl hp)
    · intro p hp
      by_cases hs:p∈s
      · simpa [hs,h p hs hp] using hh p (Or.inr hp)
      · simpa [hs] using hh p (Or.inr hp)

lemma future_isPi (X:ℕ→ℕ→Ω→ℕ) (n:ℕ):IsPiSystem (futureCylinders X n):=by
  rintro _ ⟨s,a,hs,rfl⟩ _ ⟨t,b,ht,rfl⟩ ⟨ω,hω⟩
  have hc:∀ p∈s,p∈t→a p=b p:=by
    intro p hp hpt
    exact (hω.1 p hp).symm.trans (hω.2 p hpt)
  refine ⟨s∪t,fun p=>if p∈s then a p else b p,?_,cylinder_inter X s t a b hc⟩
  intro p hp
  rcases Finset.mem_union.mp hp with h|h
  exacts [hs p h,ht p h]

lemma future_coord (X:ℕ→ℕ→Ω→ℕ) {n:ℕ} (p:Coord) (hp:n≤p.1):
    FutureMeasurable X n (X p.1 p.2):=by
  apply Measurable.of_comap_le
  unfold futureSigma
  have h1:MeasurableSpace.comap (X (n+(p.1-n)) p.2) (inferInstance:MeasurableSpace ℕ)≤
      ⨆ i:ℕ,MeasurableSpace.comap (X (n+(p.1-n)) i) (inferInstance:MeasurableSpace ℕ):=le_iSup (fun i:ℕ=>MeasurableSpace.comap (X (n+(p.1-n)) i) (inferInstance:MeasurableSpace ℕ)) p.2
  have hh:=h1.trans (le_iSup (fun j:ℕ=>⨆ i:ℕ,MeasurableSpace.comap (X (n+j) i) (inferInstance:MeasurableSpace ℕ)) (p.1-n))
  simpa only [Nat.add_sub_of_le hp] using hh

lemma cylinder_as_iInter (X:ℕ→ℕ→Ω→ℕ) (s:Finset Coord) (a:Coord→ℕ):
    cylinder X s a=⋂ p∈s,{ω|X p.1 p.2 ω=a p}:=by ext ω; simp [cylinder]

lemma future_cylinder_measurable (X:ℕ→ℕ→Ω→ℕ) (n:ℕ) {C:Set Ω}
    (hC:C∈futureCylinders X n):@MeasurableSet Ω (futureSigma X n) C:=by
  obtain ⟨s,a,hs,rfl⟩:=hC
  rw [cylinder_as_iInter]
  exact MeasurableSet.biInter s.finite_toSet.countable (fun p hp=>future_coord X p (hs p hp) (measurableSet_singleton _))

lemma future_generated (X:ℕ→ℕ→Ω→ℕ) (n:ℕ):
    futureSigma X n=MeasurableSpace.generateFrom (futureCylinders X n):=by
  apply le_antisymm
  · unfold futureSigma
    apply iSup_le
    intro j
    apply iSup_le
    intro i
    letI:MeasurableSpace Ω:=MeasurableSpace.generateFrom (futureCylinders X n)
    have hm:Measurable (X (n+j) i):=by
      intro t ht
      have he:(X (n+j) i)⁻¹' t=⋃ a:t,cylinder X {(n+j,i)} (fun _=>a.val):=by
        ext ω
        simp [cylinder]
      rw [he]
      apply MeasurableSet.iUnion
      intro a
      exact MeasurableSpace.measurableSet_generateFrom ⟨{(n+j,i)},fun _=>a.val,by simp,rfl⟩
    exact hm.comap_le
  · exact MeasurableSpace.generateFrom_le (fun C hC=>future_cylinder_measurable X n hC)

#print axioms cylinder_inter
#print axioms future_generated
end Branching
