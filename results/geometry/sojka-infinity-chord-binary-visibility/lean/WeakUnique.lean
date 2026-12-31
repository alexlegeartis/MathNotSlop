import WeakProbe
import Rational
open Set
open scoped RealInnerProductSpace
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Type*} [Finite P] [Finite Q]

/-- Same countable uniqueness criterion when plus sites may lie on the
boundary of a competitor. -/
theorem weak_unique_test {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    (center : ℕ→E) (hd : DenseRange center) (pars : ℕ→E×ℝ) (hp : DenseRange pars) :
    (∃! M, WeakRealizes D M) ↔
    ¬ ∃ n k : ℕ, center n ∉ affineHalf (pars k) ∧
      WeakMemberTest A center (center n) ∧ WeakOuterTest A center (affineHalf (pars k)) := by
  constructor
  · rintro ⟨K,hK,hu⟩ ⟨n,k,hout,hm,ho⟩
    obtain ⟨M,hM,hn⟩ := (weak_member_exact hD A center hd _).mp hm
    obtain ⟨N,hN,hNH⟩ := (weak_outer_exact hD A center hd _ (affineHalf_convex _) (affineHalf_closed _)).mp ho
    have he : M=N := (hu M hM).trans (hu N hN).symm
    rw [he] at hn
    exact hout (hNH hn)
  · intro h
    obtain ⟨K,hK⟩ := hD
    have hD : Consistent D := ⟨K,hK⟩
    refine ⟨K,realizes_weak hK,?_⟩
    intro N hN
    by_contra hne
    have hsep {M L : Set E} (hM : WeakRealizes D M) (hL : WeakRealizes D L) (hnot : ¬M ⊆ L) : False := by
      obtain ⟨n,hn,hnL⟩ := dense_in_difference center hd hM.1 hL.1.compact.isClosed hnot
      obtain ⟨k,hLH,hnH⟩ := probe_separation pars hp hL.1 hnL
      exact h ⟨n,k,hnH,(weak_member_exact hD A center hd _).mpr ⟨M,hM,interior_subset hn⟩,
        (weak_outer_exact hD A center hd _ (affineHalf_convex _) (affineHalf_closed _)).mpr ⟨L,hL,hLH⟩⟩
    by_cases hsub : N ⊆ K
    · exact hsep (realizes_weak hK) hN (fun hs=>hne (Subset.antisymm hsub hs))
    · exact hsep hN (realizes_weak hK) hsub

theorem weak_union_test {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    (center : ℕ→E) (hd : DenseRange center) :
    {x | ∃ M, WeakRealizes D M ∧ x ∈ M} = {x | WeakMemberTest A center x} := by
  ext x
  exact (weak_member_exact hD A center hd x).symm

theorem weak_intersection_test {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    (center : ℕ→E) (hd : DenseRange center) (pars : ℕ→E×ℝ) (hp : DenseRange pars) :
    {x | ¬ ∀ M, WeakRealizes D M → x ∈ M} =
      {x | ∃ k, WeakOuterTest A center (affineHalf (pars k)) ∧ x ∉ affineHalf (pars k)} := by
  classical
  ext x
  constructor
  · intro hx
    change ¬∀ M, WeakRealizes D M → x ∈ M at hx
    push Not at hx
    obtain ⟨M,hM,hxM⟩ := hx
    obtain ⟨k,hMH,hxH⟩ := probe_separation pars hp hM.1 hxM
    exact ⟨k,(weak_outer_exact hD A center hd _ (affineHalf_convex _) (affineHalf_closed _)).mpr ⟨M,hM,hMH⟩,hxH⟩
  · rintro ⟨k,hk,hx⟩ hh
    obtain ⟨M,hM,hMH⟩ := (weak_outer_exact hD A center hd _ (affineHalf_convex _) (affineHalf_closed _)).mp hk
    exact hx (hMH (hh M hM))

theorem literal_weak_unique_test (p : P→E) (q : Q→E) {K : Set E} (hK : Body K)
    (hp : ∀ i, p i∈interior K) (hq : ∀ j, q j∈interior K)
    (A : Samples (measured p q K)) (center : ℕ→E) (hd : DenseRange center)
    (pars : ℕ→E×ℝ) (hpar : DenseRange pars) :
    (∃! M, WeakRadialRealizes p q K M) ↔
      ¬∃ n k, center n ∉ affineHalf (pars k) ∧ WeakMemberTest A center (center n) ∧
        WeakOuterTest A center (affineHalf (pars k)) := by
  simp only [← weak_source_bridge p q hK hp hq]
  exact weak_unique_test (measured_consistent p q hK hp hq) A center hd pars hpar

theorem literal_weak_union_test (p : P→E) (q : Q→E) {K : Set E} (hK : Body K)
    (hp : ∀ i, p i∈interior K) (hq : ∀ j, q j∈interior K)
    (A : Samples (measured p q K)) (center : ℕ→E) (hd : DenseRange center) :
    {x | ∃ M, WeakRadialRealizes p q K M ∧ x∈M} = {x | WeakMemberTest A center x} := by
  simp only [← weak_source_bridge p q hK hp hq]
  exact weak_union_test (measured_consistent p q hK hp hq) A center hd

theorem literal_weak_intersection_test (p : P→E) (q : Q→E) {K : Set E} (hK : Body K)
    (hp : ∀ i, p i∈interior K) (hq : ∀ j, q j∈interior K)
    (A : Samples (measured p q K)) (center : ℕ→E) (hd : DenseRange center)
    (pars : ℕ→E×ℝ) (hpar : DenseRange pars) :
    {x | ¬ ∀ M, WeakRadialRealizes p q K M → x∈M} =
    {x | ∃ k, WeakOuterTest A center (affineHalf (pars k)) ∧ x∉affineHalf (pars k)} := by
  simp only [← weak_source_bridge p q hK hp hq]
  exact weak_intersection_test (measured_consistent p q hK hp hq) A center hd pars hpar

/-- Both variants use the same actual rational enumeration and data samples;
only the plus-site neighborhoods are optional. -/
theorem literal_both_rational_criteria (n : ℕ) (p : P→EuclideanSpace ℝ (Fin n)) (q : Q→EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Body K)
    (hp : ∀ i, p i∈interior K) (hq : ∀ j, q j∈interior K) :
    ∃ (A : Samples (measured p q K)) (e : ℕ→(Fin n→ℚ)) (f : ℕ→((Fin n→ℚ)×ℚ)),
      Function.Surjective e ∧ Function.Surjective f ∧
      let center := fun k=>rationalVec n (e k)
      let pars := fun k=>(rationalVec n (f k).1,((f k).2:ℝ))
      ((∃! M, RadialRealizes p q K M) ↔ ¬∃ j k, center j ∉ affineHalf (pars k) ∧
        MemberTest A center (center j) ∧ OuterTest A center (affineHalf (pars k))) ∧
      ((∃! M, WeakRadialRealizes p q K M) ↔ ¬∃ j k, center j ∉ affineHalf (pars k) ∧
        WeakMemberTest A center (center j) ∧ WeakOuterTest A center (affineHalf (pars k))) := by
  obtain ⟨A⟩ := samples_exist (measured_consistent p q hK hp hq)
  obtain ⟨e,f,he,hf,hd,hpar⟩ := rational_enumerations n
  exact ⟨A,e,f,he,hf,literal_unique_test p q hK hp hq A _ hd _ hpar,
    literal_weak_unique_test p q hK hp hq A _ hd _ hpar⟩

/-- If every plus site is also a minus site, the strict and weak families are
identical. In particular both counterexamples of Conjecture 1.25 retain
their statements under either interpretation. -/
theorem same_sites_strict_weak (p : P→E) (q : Q→E) (cover : ∀ i, ∃ j, p i=q j) (K M : Set E) :
    WeakRadialRealizes p q K M ↔ RadialRealizes p q K M := by
  constructor
  · rintro ⟨hM,hp,hq⟩
    refine ⟨hM,?_,hq⟩
    intro i
    obtain ⟨j,hj⟩ := cover i
    exact ⟨hj.symm ▸ (hq j).1,(hp i).2⟩
  · rintro ⟨hM,hp,hq⟩
    exact ⟨hM,fun i=>⟨interior_subset (hp i).1,(hp i).2⟩,hq⟩

end SOJ
