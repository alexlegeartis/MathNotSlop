import Diametral
import Strict
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Infinite I]
variable {e : I→H} (he : Orthonormal ℝ e)
def DiamAt (e : I→H) (A : Set (H × ℝ)) (D : ℝ) :=
  A.Nonempty ∧ (∀ a∈A,∀ b∈A,N e (a-b)≤D) ∧ (∀ r<D,∃ a∈A,∃ b∈A,r<N e (a-b))
def RadiusVals (e : I→H) (A C : Set (H × ℝ)) : Set ℝ :=
  {r | ∃ c∈C,∀ a∈A,N e (a-c)≤r}
def radius (e : I→H) (A C : Set (H × ℝ)) := sInf (RadiusVals e A C)
def absJung (e : I→H) : ℝ := sSup {j | ∃ A : Set (H × ℝ),DiamAt e A 1 ∧ j = 2*radius e A univ}
def selfJung (e : I→H) : ℝ := sSup {j | ∃ A : Set (H × ℝ),DiamAt e A 1 ∧ j = 2*radius e A (Hull A)}
lemma rad_below {A C : Set (H × ℝ)} (hne : A.Nonempty) : BddBelow (RadiusVals e A C) := by
  obtain ⟨a,ha⟩ := hne
  refine ⟨0,?_⟩
  rintro r ⟨c,hc,hr⟩
  exact (N_nonneg (a-c)).trans (hr a ha)
lemma rad_ub {A C : Set (H × ℝ)} (hne : A.Nonempty) {c : H × ℝ} (hc : c∈C) {r : ℝ}
    (h : ∀ a∈A,N e (a-c)≤r) : radius e A C ≤ r :=
  csInf_le (rad_below hne) ⟨c,hc,h⟩
include he
lemma self_ub {A : Set (H × ℝ)} (hA : DiamAt e A 1) : radius e A (Hull A) ≤ 1 := by
  obtain ⟨c,hc⟩ := hA.1
  exact rad_ub hA.1 (mem_Hull he hc) (fun a ha => hA.2.1 a ha c hc)
lemma Cspike_diam_exact : DiamAt e (Cspike e) 1 := by
  let i : I := Classical.choice (inferInstance : Nonempty I)
  refine ⟨⟨spike e i,spike_mem he i⟩,Cspike_diam he,?_⟩
  intro r hr
  obtain ⟨a,ha,haa⟩ := Cspike_self he (spike_mem he i) hr
  exact ⟨a,ha,spike e i,spike_mem he i,haa⟩
lemma Hull_closed_convex {C : Set (H × ℝ)} (hc : IsClosed C) (hconv : Convex ℝ C) :
    Hull C=C := subset_antisymm (closure_minimal (convexHull_min Subset.rfl hconv) hc)
      (fun a ha => mem_Hull he ha)
lemma Cspike_selfRadius : radius e (Cspike e) (Hull (Cspike e)) = 1 := by
  have hD := Cspike_diam_exact he
  apply le_antisymm (self_ub he hD)
  obtain ⟨c,hc⟩ := hD.1
  change 1 ≤ sInf (RadiusVals e (Cspike e) (Hull (Cspike e)))
  have hne : (RadiusVals e (Cspike e) (Hull (Cspike e))).Nonempty :=
    ⟨1,⟨c,mem_Hull he hc,fun a ha => hD.2.1 a ha c hc⟩⟩
  apply le_csInf hne
  rintro r ⟨b,hb,h⟩
  have HH : Hull (Cspike e)=Cspike e :=
    Hull_closed_convex he (C:=Cspike e) (closed_Hull he _) (convex_Hull he _)
  have hb' : b∈Cspike e := by rwa [HH] at hb
  by_contra! hr
  obtain ⟨a,ha,hA⟩ := Cspike_self he hb' hr
  exact (not_lt_of_ge (h a ha)) hA
lemma selfJung_eq_two : selfJung e=2 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨2*radius e (Cspike e) (Hull (Cspike e)),⟨Cspike e,Cspike_diam_exact he,rfl⟩⟩
    · rintro j ⟨A,hA,rfl⟩
      linarith [self_ub he hA]
  · have hb : BddAbove {j | ∃ A : Set (H × ℝ),DiamAt e A 1 ∧ j=2*radius e A (Hull A)} := by
      refine ⟨2,?_⟩
      rintro j ⟨A,hA,rfl⟩
      linarith [self_ub he hA]
    apply le_csSup hb
    exact ⟨Cspike e,Cspike_diam_exact he,by rw [Cspike_selfRadius he]; norm_num⟩
lemma absJung_lt_of_uniform {r : ℝ} (hr : r<1)
    (hu : ∀ A : Set (H×ℝ),A.Nonempty → (∀a∈A,∀b∈A,N e (a-b)≤1) →
      ∃ c,∀ a∈A,N e (a-c)≤r) : absJung e<2 := by
  have B : absJung e ≤ 2*r := by
    apply csSup_le
    · exact ⟨2*radius e (Cspike e) univ,⟨Cspike e,Cspike_diam_exact he,rfl⟩⟩
    · rintro j ⟨A,hA,rfl⟩
      obtain ⟨c,hc⟩ := hu A hA.1 hA.2.1
      linarith [rad_ub (e:=e) hA.1 (mem_univ c) hc]
  linarith
omit he in
def DiametralAt (e : I→H) (C : Set (H×ℝ)) (D : ℝ) : Prop :=
  C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
  (∀ a∈C,∀ b∈C,N e (a-b)≤D) ∧ (∀ b∈C,∀ r<D,∃ a∈C,r<N e (a-b))
omit he in
def CompleteAt (e : I→H) (C : Set (H×ℝ)) (D : ℝ) :=
  ∀ c : H×ℝ,(∀ a∈C,N e (a-c) ≤ D) → c∈C
lemma Cspike_diametral : DiametralAt e (Cspike e) 1 :=
  ⟨(Cspike_diam_exact he).1,closed_Hull he _,convex_Hull he _,Cspike_diam he,fun b hb r hr => Cspike_self he hb hr⟩
lemma no_complete_diametral (wc : WeakCompactness H) {C : Set (H×ℝ)} {D : ℝ}
    (hD : 0<D) (hC : DiametralAt e C D) : ¬ CompleteAt e C D := by
  intro hComp
  obtain ⟨c,r,hr,hc⟩ := strict_center he wc hD hC.1 hC.2.2.2.1
  have hb := hComp c (fun a ha => (hc a ha).trans hr.le)
  obtain ⟨a,ha,hA⟩ := hC.2.2.2.2 c hb r hr
  exact not_lt_of_ge (hc a ha) hA
lemma G_radius (wc : WeakCompactness H) {A : Set (H×ℝ)} {D : ℝ} (hD : 0<D)
    (hA : DiamAt e A D) : radius e A univ<D := by
  obtain ⟨c,r,hr,hc⟩ := strict_center he wc hD hA.1 hA.2.1
  exact lt_of_le_of_lt (rad_ub hA.1 (mem_univ c) hc) hr
end MP
