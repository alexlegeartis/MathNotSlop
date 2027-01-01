module
public import Compact
@[expose] public section
open scoped Matrix BigOperators Topology
open Matrix Finset Filter Set
namespace TetraGeom

def Exposed (P Q : Tet) (R : M) : Prop :=
  ∃ (i j k : Fin 4), j≠k ∧
    dot (P.normal i) (R *ᵥ Q.vertex j)=support P Q R i ∧
    dot (P.normal i) (R *ᵥ Q.vertex k)=support P Q R i

theorem mat_sum_mulVec {ι : Type*} [Fintype ι] (A : ι→M) (x : V) :
    (∑ b,A b) *ᵥ x=∑ b,A b *ᵥ x := by
  ext i
  simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Matrix.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

theorem six_energy_linear (P Q : Tet) (R : M) (c s : ℝ) (J : Fin 4→Fin 4)
    (hJ : ∀ i,support P Q R i=dot (P.normal i) (R *ᵥ Q.vertex (J i)))
    (hU : ∀ b : Fin 6,∀ i,support P Q (six c s b*R) i=
       dot (P.normal i) ((six c s b*R) *ᵥ Q.vertex (J i))) :
    ∑ b : Fin 6,energy P Q (six c s b*R)=(2+4*c)*energy P Q R := by
  unfold energy
  simp_rw [hU,hJ,←Matrix.mulVec_mulVec]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←dot_sum,←mat_sum_mulVec,six_sum,Matrix.smul_mulVec,Matrix.one_mulVec,dot_smul]

theorem locally_same_vertices (P Q : Tet) (R : M) (J : Fin 4→Fin 4)
    (hJ : ∀ i,support P Q R i=dot (P.normal i) (R *ᵥ Q.vertex (J i)))
    (hn : ¬Exposed P Q R) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ b : Fin 6,∀ i : Fin 4,
      support P Q (six (ratC t) (ratS t) b*R) i =
        dot (P.normal i) ((six (ratC t) (ratS t) b*R) *ᵥ Q.vertex (J i)) := by
  have hstrict (i j : Fin 4) (hne : j≠J i) :
      dot (P.normal i) (R *ᵥ Q.vertex j)<dot (P.normal i) (R *ᵥ Q.vertex (J i)) := by
    have hh := support_ge P Q R i j
    rw [hJ] at hh
    apply lt_of_le_of_ne hh
    intro he
    apply hn
    exact ⟨i,j,J i,hne,he.trans (hJ i).symm,(hJ i).symm⟩
  have he : ∀ᶠ t : ℝ in 𝓝 0,∀ b : Fin 6,∀ i j : Fin 4,
      dot (P.normal i) ((six (ratC t) (ratS t) b*R) *ᵥ Q.vertex j)≤
      dot (P.normal i) ((six (ratC t) (ratS t) b*R) *ᵥ Q.vertex (J i)) := by
    rw [Filter.eventually_all]
    intro b
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases h : j=J i
    · subst j
      exact Eventually.of_forall fun _=>le_rfl
    · have h0 := hstrict i j h
      have hh := (rotation_val_cont P Q R b i j).continuousAt.eventually_lt
        (rotation_val_cont P Q R b i (J i)).continuousAt (by
          change dot (P.normal i) ((six (ratC 0) (ratS 0) b*R) *ᵥ Q.vertex j) <
            dot (P.normal i) ((six (ratC 0) (ratS 0) b*R) *ᵥ Q.vertex (J i))
          rw [six_zero,Matrix.one_mul]
          exact h0)
      exact hh.mono fun _ hx=>hx.le
  filter_upwards [he] with t ht b i
  apply le_antisymm
  · exact support_le _ _ _ _ _ (ht b i)
  · exact support_ge _ _ _ _ _

/-- At every proper-rotation minimizer at least one pair of distinct
source vertices realizes the same maximizing facet support. -/
theorem minimizer_exposed (P Q : Tet) (R : M) (hR : Proper R)
    (hm : ∀ S : M,Proper S → energy P Q R≤energy P Q S) :
    Exposed P Q R := by
  by_contra hn
  choose J hJ using support_attain P Q R
  have he := locally_same_vertices P Q R J hJ hn
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp he
  let t := ε/2
  have ht : 0<t := by dsimp [t]; positivity
  have hdist : dist t 0<ε := by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht]
    dsimp [t]
    linarith
  have hU := hε' hdist
  have hsum := six_energy_linear P Q R (ratC t) (ratS t) J hJ hU
  have hg (b : Fin 6) : energy P Q R≤energy P Q (six (ratC t) (ratS t) b*R) :=
    hm _ (proper_mul (six_proper (rat_circle t) b) hR)
  have hh := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 6))) (fun b _=>hg b)
  rw [hsum] at hh
  simp at hh
  have hpos := energy_positive P Q R hR.1
  have hc := ratC_lt_one (ne_of_gt ht)
  nlinarith [mul_pos (sub_pos.mpr hc) hpos]

theorem contact_constraint (P Q : Tet) (R : M) (h : Exposed P Q R) :
    ∃ (i j k : Fin 4), j≠k ∧ dot (P.normal i) (R *ᵥ (Q.vertex j-Q.vertex k))=0 := by
  obtain ⟨i,j,k,hjk,hj,hk⟩ := h
  refine ⟨i,j,k,hjk,?_⟩
  rw [Matrix.mulVec_sub,dot_sub,hj,hk,sub_self]

theorem proper_fit_contact (P Q : Tet) :
    (∃ R : M,Proper R ∧ ∃ t,setFit P Q R t) ↔
      ∃ (R : M) (i j k : Fin 4), Proper R ∧ j≠k ∧
        dot (P.normal i) (R *ᵥ (Q.vertex j-Q.vertex k))=0 ∧ energy P Q R≤1 := by
  constructor
  · rintro ⟨S,hS,t,ht⟩
    obtain ⟨R,hR,hm⟩ := proper_min P Q
    obtain ⟨i,j,k,hjk,hc⟩ := contact_constraint P Q R (minimizer_exposed P Q R hR hm)
    exact ⟨R,i,j,k,hR,hjk,hc,(hm S hS).trans ((eliminate_translation P Q S).mp ⟨t,ht⟩)⟩
  · rintro ⟨R,i,j,k,hR,hjk,hc,hE⟩
    exact ⟨R,hR,(eliminate_translation P Q R).mpr hE⟩

#print axioms TetraGeom.minimizer_exposed
#print axioms TetraGeom.proper_fit_contact
end TetraGeom
