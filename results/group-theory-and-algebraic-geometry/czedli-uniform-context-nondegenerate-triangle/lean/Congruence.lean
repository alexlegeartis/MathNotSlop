import Fiber
import Operation

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set Relation
namespace Czedli
variable {X : Type*}

/-- Uniform equivalence (= all classes have the same cardinality). -/
def ClassUniform [Fintype X] (s : Setoid X) : Prop :=
  ∀ x y : X, cardSet {z : X | s.r z x} = cardSet {z : X | s.r z y}

/-- The meet of two equivalence relations, exactly simultaneous
membership in both equivalence classes. -/
def meetSetoid (s t : Setoid X) : Setoid X where
  r x y := s.r x y ∧ t.r x y
  iseqv := ⟨fun x => ⟨s.iseqv.refl x,t.iseqv.refl x⟩,
    fun h => ⟨s.iseqv.symm h.1,t.iseqv.symm h.2⟩,
    fun h k => ⟨s.iseqv.trans h.1 k.1,t.iseqv.trans h.2 k.2⟩⟩

lemma fiber_qmap_class (s : Setoid X) (x : X) :
    fiber (qmap s) (qmap s x) = {z : X | s.r z x} := by
  ext z
  exact qmap_eq_iff s

theorem qmap_fiber_uniform [Fintype X] (s : Setoid X) (h : ClassUniform s) :
    FiberUniform (qmap s) := by
  intro a b
  obtain ⟨x,rfl⟩ := qmap_surj s a
  obtain ⟨y,rfl⟩ := qmap_surj s b
  rw [fiber_qmap_class,fiber_qmap_class]
  exact h x y

lemma meetFiber_class (s t : Setoid X) (x : X) :
    meetFiber (qmap s) (qmap t) (qmap s x) (qmap t x) =
      {z : X | (meetSetoid s t).r z x} := by
  ext z
  change (qmap s z = qmap s x ∧ qmap t z = qmap t x) ↔ (s.r z x ∧ t.r z x)
  rw [qmap_eq_iff,qmap_eq_iff]

theorem qmap_pair_uniform [Fintype X] (s t : Setoid X) (x₀ : X)
    (h : ClassUniform (meetSetoid s t)) : PairUniform (qmap s) (qmap t) := by
  let S : Set X := {z | (meetSetoid s t).r z x₀}
  have hx₀ : x₀ ∈ S := (meetSetoid s t).iseqv.refl x₀
  refine ⟨cardSet S,Finset.card_pos.mpr ⟨x₀,mem_fs.mpr hx₀⟩,?_⟩
  intro a b hab
  obtain ⟨x,hx,hy⟩ := hab
  rw [←hx,←hy,meetFiber_class]
  exact h x x₀

/-- The class-incidence relation is closed under the coordinatewise
majority term; this is checked from a representative of each edge. -/
theorem overlap_compatible (M : MajorityTerm X) (s t : Setoid X)
    (hs : Compatible M s) (ht : Compatible M t) :
    ∀ a b d x y z, overlap (qmap s) (qmap t) a x →
      overlap (qmap s) (qmap t) b y → overlap (qmap s) (qmap t) d z →
      overlap (qmap s) (qmap t) ((quotientMajority M s hs).m a b d)
        ((quotientMajority M t ht).m x y z) := by
  intro a b d x y z
  rintro ⟨u,hu,hu'⟩ ⟨v,hv,hv'⟩ ⟨w,hw,hw'⟩
  refine ⟨M.m u v w,?_,?_⟩
  · change qmap s (M.m u v w) = classM M s a b d
    rw [←hu,←hv,←hw,classM_hom M s hs]
  · change qmap t (M.m u v w) = classM M t x y z
    rw [←hu',←hv',←hw',classM_hom M t ht]

/-- Equality of the two possible relational composites of congruences. -/
def Permute (s t : Setoid X) : Prop :=
  ∀ x z : X, (∃ y : X, s.r x y ∧ t.r y z) ↔ (∃ y : X, t.r x y ∧ s.r y z)

/-- Exact algebraic consequence in the note: uniform α, β, and α∧β
compatible with a majority term are permutable. The proof handles
nontrivial meets directly by the uniform fiber-cardinality theorem,
and all join blocks via the local graph theorem. No prerequisite
"congruences already permute" or external theorem is assumed. -/
theorem uniform_congruences_permute [Fintype X] (M : MajorityTerm X) (s t : Setoid X)
    (hMs : Compatible M s) (hMt : Compatible M t)
    (hUs : ClassUniform s) (hUt : ClassUniform t)
    (hUm : ClassUniform (meetSetoid s t)) : Permute s t := by
  classical
  intro x z
  letI : Fintype (Quotient s) := Fintype.ofSurjective (qmap s) (qmap_surj s)
  letI : Fintype (Quotient t) := Fintype.ofSurjective (qmap t) (qmap_surj t)
  let R := overlap (qmap s) (qmap t)
  let G := ofRelation R
  let GM : G.Majority := ofRelation_majority R (quotientMajority M s hMs)
    (quotientMajority M t hMt) (overlap_compatible M s t hMs hMt)
  have hs : G.Subdirect := ofRelation_subdirect R
    (overlap_subdirect (qmap s) (qmap t) (qmap_surj s) (qmap_surj t))
  have hu : G.Uniform := ofRelation_uniform R
    (overlap_uniform (qmap s) (qmap t) (qmap_fiber_uniform s hUs)
      (qmap_fiber_uniform t hUt) (qmap_pair_uniform s t x hUm))
  have hdir : ∀ a b : X, (∃ c, s.r a c ∧ t.r c b) → ∃ d, t.r a d ∧ s.r d b := by
    intro a b
    rintro ⟨c,hac,hcb⟩
    let v₀ : Sum (Quotient s) (Quotient t) := Sum.inl (qmap s b)
    let v₁ : Sum (Quotient s) (Quotient t) := Sum.inr (qmap t b)
    let v₂ : Sum (Quotient s) (Quotient t) := Sum.inl (qmap s a)
    let v₃ : Sum (Quotient s) (Quotient t) := Sum.inr (qmap t a)
    have h01 : G.adj v₀ v₁ := ⟨b,rfl,rfl⟩
    have h12 : G.adj v₁ v₂ :=
      ⟨c,(qmap_eq_iff s).mpr (s.iseqv.symm hac),(qmap_eq_iff t).mpr hcb⟩
    have h23 : G.adj v₂ v₃ := ⟨a,rfl,rfl⟩
    have hr : G.Reach v₀ v₃ := ((ReflTransGen.single h01).tail h12).tail h23
    have he : G.adj v₀ v₃ := G.majority_complete_components GM hs hu hr rfl
    obtain ⟨d,hdS,hdT⟩ := he
    exact ⟨d,t.iseqv.symm ((qmap_eq_iff t).mp hdT),(qmap_eq_iff s).mp hdS⟩
  constructor
  · exact hdir x z
  · rintro ⟨y,hxy,hyz⟩
    obtain ⟨w,hzw,hwx⟩ := hdir z x ⟨y,s.iseqv.symm hyz,t.iseqv.symm hxy⟩
    exact ⟨w,s.iseqv.symm hwx,t.iseqv.symm hzw⟩

/-- General finite uniform majority algebra: the actual congruence
family may be strictly smaller than all equivalences compatible with
the majority operation. Meets stay in that family. -/
theorem uniform_majority_algebra_permutable [Fintype X] (M : MajorityTerm X)
    (congruences : Set (Setoid X))
    (hM : ∀ s ∈ congruences, Compatible M s)
    (hMeet : ∀ s ∈ congruences, ∀ t ∈ congruences, meetSetoid s t ∈ congruences)
    (hU : ∀ s ∈ congruences, ClassUniform s) :
    ∀ s ∈ congruences, ∀ t ∈ congruences, Permute s t := by
  intro s hs t ht
  exact uniform_congruences_permute M s t (hM s hs) (hM t ht) (hU s hs) (hU t ht)
    (hU _ (hMeet s hs t ht))

#print axioms meetFiber_class
#print axioms qmap_pair_uniform
#print axioms uniform_congruences_permute
#print axioms uniform_majority_algebra_permutable
end Czedli
