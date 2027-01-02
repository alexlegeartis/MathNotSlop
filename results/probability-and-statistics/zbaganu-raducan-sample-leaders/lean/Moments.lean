import Distinct
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace ZR
noncomputable section
variable {X : Type*} [MeasurableSpace X] (O : MOrder X) (μ : Measure X) [IsProbabilityMeasure μ]
def dual : MOrder X where
  rel := fun x y=>O.rel y x
  refl := O.refl
  trans := fun h k=>O.trans k h
  antisymm := fun h k=>O.antisymm k h
  meas := measurable_swap O.meas
lemma great_unique {n : ℕ} {v : Fin n→X} (hv : Function.Injective v) {i j : Fin n}
    (hi : v∈greatAt O i) (hj : v∈greatAt O j) : i=j :=
  hv (O.antisymm (hj i) (hi j))
lemma least_unique {n : ℕ} {v : Fin n→X} (hv : Function.Injective v) {i j : Fin n}
    (hi : v∈leastAt O i) (hj : v∈leastAt O j) : i=j :=
  hv (O.antisymm (hi j) (hj i))
lemma great_single (n : ℕ) (i : Fin (n+1)) :
    (iid μ (n+1)).real (greatAt O i)=∫ y,p O μ y^n ∂μ := by
  let S : Set (X×(Fin n→X)) := {z | ∀ k, O.rel (z.2 k) z.1}
  have hs : MeasurableSet S := by
    rw [show S = ⋂ k : Fin n, (fun z : X×(Fin n→X)=>(z.2 k,z.1)) ⁻¹' {z : X×X | O.rel z.1 z.2} by ext z; simp [S]]
    exact MeasurableSet.iInter fun k=>(((measurable_pi_apply k).comp measurable_snd).prodMk measurable_fst) O.meas
  have E : split1 i ⁻¹' S=greatAt O i := by
    ext v
    change (∀ k, O.rel (v (i.succAbove k)) (v i)) ↔ ∀ j,O.rel (v j) (v i)
    rw [i.forall_iff_succAbove]
    simp [O.refl]
  rw [←E,mp_real (split1_mp μ i) hs, fiber_real hs]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y=>iid_all μ n (below O y)
lemma both_single (n : ℕ) (hn : 0<n) (i : Fin (n+2)) (j : Fin (n+1)) :
    (iid μ (n+2)).real (leastAt O i ∩ greatAt O (i.succAbove j)) =
    ∫ z,h O μ z^n ∂(μ.prod μ) := by
  let S : Set ((X×X)×(Fin n→X)) := {z | ∀ k, z.2 k∈between O z.1}
  have hs : MeasurableSet S := by
    rw [show S = ⋂ k : Fin n, (fun z : (X×X)×(Fin n→X)=>(z.1,z.2 k)) ⁻¹' {z | z.2∈between O z.1} by ext z; simp [S]]
    exact MeasurableSet.iInter fun k=>(measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) (between_joint O)
  have E : split2 i j ⁻¹' S=leastAt O i ∩ greatAt O (i.succAbove j) := by
    ext v
    change (∀ k, O.rel (v i) (v (i.succAbove (j.succAbove k))) ∧ O.rel (v (i.succAbove (j.succAbove k))) (v (i.succAbove j))) ↔
      (∀ k, O.rel (v i) (v k)) ∧ ∀ k, O.rel (v k) (v (i.succAbove j))
    constructor
    · intro H
      have e := H ⟨0,hn⟩
      have hij := O.trans e.1 e.2
      constructor
      · rw [i.forall_iff_succAbove,j.forall_iff_succAbove]
        exact ⟨O.refl _,hij,fun k=>(H k).1⟩
      · rw [i.forall_iff_succAbove,j.forall_iff_succAbove]
        exact ⟨hij,O.refl _,fun k=>(H k).2⟩
    · rintro ⟨H,J⟩ k; exact ⟨H _,J _⟩
  rw [←E,mp_real (split2_mp μ i j) hs,fiber_real hs]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z=>iid_all μ n (between O z)
variable [NullSingletonClass μ]
lemma a_moment (n : ℕ) : a O μ (n+1)=(n+1:ℝ)*(∫ y,p O μ y^n ∂μ) := by
  unfold a G
  rw [event_sum O μ (greatAt O) (greatAt_meas O) (fun v hv i j hi hj => great_unique O hv hi hj)]
  simp [great_single O μ,Finset.sum_const,nsmul_eq_mul]
lemma b_moment (n : ℕ) : b O μ (n+1)=(n+1:ℝ)*(∫ y,q O μ y^n ∂μ) := a_moment (dual O) μ n
lemma both_union (n : ℕ) : C O (n+2) =ᵐ[iid μ (n+2)]
    ⋃ z : Fin (n+2) × Fin (n+1), leastAt O z.1 ∩ greatAt O (z.1.succAbove z.2) := by
  filter_upwards [inj_ae O μ (n+2)] with v hv
  apply propext
  change v∈C O (n+2) ↔ v∈⋃ z : Fin (n+2) × Fin (n+1), leastAt O z.1 ∩ greatAt O (z.1.succAbove z.2)
  constructor
  · intro H
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp H.1
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp H.2
    have hne : i≠j := by
      intro e; subst j
      have t := hv (O.antisymm (hi (i.succAbove 0)) (hj (i.succAbove 0)))
      exact Fin.succAbove_ne i 0 t.symm
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne.symm
    exact Set.mem_iUnion.mpr ⟨(i,k),⟨hi,hj⟩⟩
  · intro H
    obtain ⟨⟨i,k⟩,hi⟩ := Set.mem_iUnion.mp H
    exact ⟨Set.mem_iUnion.mpr ⟨_,hi.2⟩,Set.mem_iUnion.mpr ⟨i,hi.1⟩⟩
lemma both_unique {n : ℕ} (v : Fin (n+2)→X) (hv : Function.Injective v)
    (i j : Fin (n+2) × Fin (n+1))
    (hi : v∈leastAt O i.1 ∩ greatAt O (i.1.succAbove i.2))
    (hj : v∈leastAt O j.1 ∩ greatAt O (j.1.succAbove j.2)) : i=j := by
  obtain ⟨i,k⟩ := i; obtain ⟨j,l⟩ := j
  have E : i=j := least_unique O hv hi.1 hj.1
  subst j
  exact Prod.ext rfl (Fin.succAbove_right_injective (great_unique O hv hi.2 hj.2))
lemma c_moment (n : ℕ) (hn : 0<n) : c O μ (n+2)=(n+2:ℝ)*(n+1:ℝ)*(∫ z,h O μ z^n ∂(μ.prod μ)) := by
  unfold c
  have E := measure_congr (both_union O μ n)
  unfold Measure.real
  rw [E]
  change (iid μ (n+2)).real (⋃ z : Fin (n+2) × Fin (n+1), leastAt O z.1 ∩ greatAt O (z.1.succAbove z.2)) = _
  rw [event_sum O μ (n:=n+2) (I:=Fin (n+2) × Fin (n+1)) (fun z=>leastAt O z.1 ∩ greatAt O (z.1.succAbove z.2)) (fun z=>(leastAt_meas O z.1).inter (greatAt_meas O (z.1.succAbove z.2))) (both_unique O)]
  simp [both_single O μ n hn,Finset.sum_const,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
end
end ZR
