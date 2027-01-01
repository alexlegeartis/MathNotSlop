import Summary
open Set Filter Topology TopologicalSpace
open scoped Topology
namespace ISMean
noncomputable section

/-- Existence in the question of Charatonik (2003), Q3.48, in metric
language. Infinite topological endpoints exclude finite trees. -/
theorem charatonik_Q348 :
    ∃ (X : Type) (d : MetricSpace X),
      letI : MetricSpace X := d
      Nonempty X ∧ CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
      (∀ f : Circle→X, Continuous f → ¬Function.Injective f) ∧
      ({p : X | ∀ (e : Ht→X), Continuous e →
        Function.Injective e → ∀ t : Ht, 0<t → t<1 → e t≠p}).Infinite ∧
      ∃ (m : X×X→X), Continuous m ∧ IsOpenMap m ∧
        (∀ x y,m (x,y)=m (y,x)) ∧ (∀ x,m (x,x)=x) := by
  exact ⟨D,metricD,inferInstance,inferInstance,inferInstance,inferInstance,
    no_circle,endpoints_infinite,meanPair,mean_cont,mean_open,mean_comm,mean_self⟩


/-- Literal nonempty Vietoris compact subsets of cardinality at most two. -/
abbrev F2Card (X : Type) [TopologicalSpace X] :=
  {K : NonemptyCompacts X // (K : Set X).encard≤2}

def f2Iso : F2Card D ≃ₜ F2 where
  toFun := fun K=>⟨K.1,(F2_iff_encard K.1).mpr K.2⟩
  invFun := fun K=>⟨K.1,(F2_iff_encard K.1).mp K.2⟩
  left_inv := fun K=>rfl
  right_inv := fun K=>rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def retCard : F2Card D → D := ret ∘ f2Iso
lemma retCard_cont : Continuous retCard := ret_cont.comp f2Iso.continuous
lemma retCard_open : IsOpenMap retCard := ret_open.comp f2Iso.isOpenMap
lemma retCard_single (K : F2Card D) (x : D) (H : (K.1 : Set D)={x}) : retCard K=x :=
  ret_of_singleton (f2Iso K) x H

/-- Literal second symmetric product form of Illanes's 2007 Problem 16. -/
theorem illanes_Problem16 :
    ∃ (X : Type) (d : MetricSpace X),
      letI : MetricSpace X := d
      Nonempty X ∧ CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
      (∀ f : Circle→X, Continuous f → ¬Function.Injective f) ∧
      ({p : X | ∀ (e : Ht→X), Continuous e →
        Function.Injective e → ∀ t : Ht, 0<t → t<1 → e t≠p}).Infinite ∧
      ∃ (m : F2Card X→X), Continuous m ∧ IsOpenMap m ∧
        ∀ K x,(K.1 : Set X)={x} → m K=x := by
  exact ⟨D,metricD,inferInstance,inferInstance,inferInstance,inferInstance,
    no_circle,endpoints_infinite,retCard,retCard_cont,retCard_open,retCard_single⟩

#print axioms illanes_Problem16
#print axioms f2Iso

#print axioms charatonik_Q348
#print axioms ternary_open_mean
#print axioms F2_iff_encard
#print axioms ret_of_singleton
end
end ISMean
