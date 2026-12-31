import Unique
import Radial
import Mathlib.Analysis.InnerProductSpace.PiL2
open Set
open scoped RealInnerProductSpace
namespace SOJ

variable {P Q : Type*} [Finite P] [Finite Q]

theorem rule_countable : Countable (Rule P Q) := by
  let f : Rule P Q → PointSlot P ⊕ ((PointSlot P×PointSlot P) ⊕ (PointSlot P×(Q×ℕ))) := fun r =>
    match r with
    | .point s => .inl s
    | .pair s t => .inr (.inl (s,t))
    | .plane s j => .inr (.inr (s,j))
  refine Function.Injective.countable (f := f) ?_
  intro r s h
  cases r <;> cases s <;> simp_all [f]

theorem variables_countable : Countable (Var P Q) := inferInstance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem clauses_countable {D : Data E P Q} (A : Samples D) {S : Set E} (B : Mand S) (H : Set E) :
    Countable (Bad A B H) := by
  letI : Countable (Rule P Q) := rule_countable
  infer_instance

/-- Rational vectors in the actual Euclidean coordinate space. -/
noncomputable def rationalVec (n : ℕ) (q : Fin n→ℚ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm (fun i => (q i:ℝ))

theorem rationalVec_dense (n : ℕ) : DenseRange (rationalVec n) := by
  let f : (i : Fin n) → ℚ → ℝ := fun _ q => q
  have hd : DenseRange (Pi.map f) := DenseRange.piMap (fun i => Rat.denseRange_cast)
  exact ((EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin n)).symm.surjective.denseRange).comp hd
    (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin n)).symm.continuous

/-- Explicitly all rational vectors and rational affine parameters, not just
unspecified dense subsets, can be enumerated as the probe sequences. -/
theorem rational_enumerations (n : ℕ) :
    ∃ (e : ℕ→(Fin n→ℚ)) (f : ℕ→((Fin n→ℚ)×ℚ)),
      Function.Surjective e ∧ Function.Surjective f ∧
      DenseRange (fun k => rationalVec n (e k)) ∧
      DenseRange (fun k => (rationalVec n (f k).1,((f k).2:ℝ))) := by
  obtain ⟨e,he⟩ := exists_surjective_nat (Fin n→ℚ)
  obtain ⟨f,hf⟩ := exists_surjective_nat ((Fin n→ℚ)×ℚ)
  refine ⟨e,f,he,hf,?_ ,?_⟩
  · have hh : Set.range (fun k => rationalVec n (e k)) = Set.range (rationalVec n) := by
      ext x; constructor
      · rintro ⟨k,rfl⟩; exact ⟨e k,rfl⟩
      · rintro ⟨v,rfl⟩; obtain ⟨k,rfl⟩ := he v; exact ⟨k,rfl⟩
    change Dense (range (fun k=>rationalVec n (e k)))
    rw [hh]
    exact rationalVec_dense n
  · have hh : Set.range (fun k => (rationalVec n (f k).1,((f k).2:ℝ))) =
        Set.range (Prod.map (rationalVec n) ((↑):ℚ→ℝ)) := by
      ext x; constructor
      · rintro ⟨k,rfl⟩; exact ⟨f k,rfl⟩
      · rintro ⟨v,rfl⟩; obtain ⟨k,rfl⟩ := hf v; exact ⟨k,rfl⟩
    change Dense (range (fun k => (rationalVec n (f k).1,((f k).2:ℝ))))
    rw [hh]
    exact (rationalVec_dense n).prodMap Rat.denseRange_cast

/-- Full literal original statement in any finite dimension, arbitrary finite
site families (including overlapping or empty sign sets). -/
theorem literal_unique_test (p : P→E) (q : Q→E) {K : Set E} (hK : Body K)
    (hp : ∀ i, p i∈interior K) (hq : ∀ j, q j∈interior K)
    (A : Samples (measured p q K)) (center : ℕ→E) (hd : DenseRange center)
    (pars : ℕ→E×ℝ) (hpar : DenseRange pars) :
    (∃! M, RadialRealizes p q K M) ↔
      ¬∃ n k, center n ∉ affineHalf (pars k) ∧ MemberTest A center (center n) ∧
        OuterTest A center (affineHalf (pars k)) := by
  simp only [← source_bridge p q hK hp hq]
  exact unique_test (measured_consistent p q hK hp hq) A center hd pars hpar

theorem literal_union_test (p : P→E) (q : Q→E) {K : Set E} (hK : Body K)
    (hp : ∀ i, p i∈interior K) (hq : ∀ j, q j∈interior K)
    (A : Samples (measured p q K)) (center : ℕ→E) (hd : DenseRange center) :
    {x | ∃ M, RadialRealizes p q K M ∧ x∈M} = {x | MemberTest A center x} := by
  simp only [← source_bridge p q hK hp hq]
  exact union_test (measured_consistent p q hK hp hq) A center hd

theorem literal_intersection_test (p : P→E) (q : Q→E) {K : Set E} (hK : Body K)
    (hp : ∀ i, p i∈interior K) (hq : ∀ j, q j∈interior K)
    (A : Samples (measured p q K)) (center : ℕ→E) (hd : DenseRange center)
    (pars : ℕ→E×ℝ) (hpar : DenseRange pars) :
    {x | ¬ ∀ M, RadialRealizes p q K M → x∈M} =
    {x | ∃ k, OuterTest A center (affineHalf (pars k)) ∧ x∉affineHalf (pars k)} := by
  simp only [← source_bridge p q hK hp hq]
  exact intersection_test (measured_consistent p q hK hp hq) A center hd pars hpar

/-- All the choices in the literal criterion exist, with no premise beyond
the body and interior sites from the source question. -/
theorem literal_rational_criterion (n : ℕ) (p : P→EuclideanSpace ℝ (Fin n)) (q : Q→EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Body K)
    (hp : ∀ i, p i∈interior K) (hq : ∀ j, q j∈interior K) :
    ∃ (A : Samples (measured p q K)) (e : ℕ→(Fin n→ℚ)) (f : ℕ→((Fin n→ℚ)×ℚ)),
      Function.Surjective e ∧ Function.Surjective f ∧
      let center := fun k=>rationalVec n (e k)
      let pars := fun k=>(rationalVec n (f k).1,((f k).2:ℝ))
      ((∃! M, RadialRealizes p q K M) ↔ ¬∃ j k, center j ∉ affineHalf (pars k) ∧
        MemberTest A center (center j) ∧ OuterTest A center (affineHalf (pars k))) := by
  obtain ⟨A⟩ := samples_exist (measured_consistent p q hK hp hq)
  obtain ⟨e,f,he,hf,hd,hpar⟩ := rational_enumerations n
  exact ⟨A,e,f,he,hf,literal_unique_test p q hK hp hq A _ hd _ hpar⟩

end SOJ
