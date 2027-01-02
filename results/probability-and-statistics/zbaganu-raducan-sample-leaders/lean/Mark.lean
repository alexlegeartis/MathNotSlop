import Distinct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Finset Filter
open scoped ENNReal
namespace ZR
noncomputable section
variable {X : Type*} [MeasurableSpace X] (O : MOrder X)
def U : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsProbabilityMeasure U := ⟨by simp [U,Real.volume_Ioo]⟩
instance : NullSingletonClass U := by unfold U; infer_instance
def markRel (x y : X×ℝ) : Prop := O.rel x.1 y.1 ∧ (x.1=y.1 → x.2≤y.2)
def markOrder : MOrder (X×ℝ) where
  rel := markRel O
  refl := fun x=>⟨O.refl _,fun _=>le_rfl⟩
  trans := by
    intro x y z hxy hyz
    refine ⟨O.trans hxy.1 hyz.1,?_⟩
    intro e
    have exy : x.1=y.1 := O.antisymm hxy.1 (e ▸ hyz.1)
    exact le_trans (hxy.2 exy) (hyz.2 (exy.symm.trans e))
  antisymm := by
    intro x y H J
    have e := O.antisymm H.1 J.1
    exact Prod.ext e (le_antisymm (H.2 e) (J.2 e.symm))
  meas := by
    let A : Set ((X×ℝ)×(X×ℝ)) := (fun z=>(z.1.1,z.2.1)) ⁻¹' {z : X×X | O.rel z.1 z.2}
    let B : Set ((X×ℝ)×(X×ℝ)) := (fun z=>(z.1.1,z.2.1)) ⁻¹' {z : X×X | z.1=z.2}
    let C : Set ((X×ℝ)×(X×ℝ)) := {z | z.1.2≤z.2.2}
    rw [show {z : (X×ℝ)×(X×ℝ) | markRel O z.1 z.2} = A ∩ (Bᶜ ∪ C) by
      ext z; simp [A,B,C,markRel]; tauto]
    exact ((measurable_fst.fst.prodMk measurable_snd.fst) O.meas).inter
      (((measurable_fst.fst.prodMk measurable_snd.fst) (diagonal_meas O)).compl.union
        (measurableSet_le measurable_fst.snd measurable_snd.snd))
def project {n : ℕ} (v : Fin n→X×ℝ) : Fin n→X := fun i=>(v i).1
lemma mark_great {n : ℕ} (v : Fin n→X×ℝ) :
    v∈G (markOrder O) n ↔ project v∈G O n := by
  classical
  simp only [G,mem_iUnion,greatAt,mem_setOf_eq]
  constructor
  · rintro ⟨i,H⟩; exact ⟨i,fun j=>(H j).1⟩
  · rintro ⟨i,H⟩
    let s := Finset.univ.filter fun k : Fin n=>(v k).1=(v i).1
    obtain ⟨j,hj,Hj⟩ := Finset.exists_max_image s (fun k=>(v k).2) ⟨i,by simp [s]⟩
    have e : (v j).1=(v i).1 := by simpa [s] using hj
    refine ⟨j,fun k=>⟨?_,?_⟩⟩
    · exact e.symm ▸ H k
    · intro ek; exact Hj k (by simp [s,ek.trans e])
lemma mark_least {n : ℕ} (v : Fin n→X×ℝ) :
    v∈L (markOrder O) n ↔ project v∈L O n := by
  classical
  simp only [L,mem_iUnion,leastAt,mem_setOf_eq]
  constructor
  · rintro ⟨i,H⟩; exact ⟨i,fun j=>(H j).1⟩
  · rintro ⟨i,H⟩
    let s := Finset.univ.filter fun k : Fin n=>(v k).1=(v i).1
    obtain ⟨j,hj,Hj⟩ := Finset.exists_min_image s (fun k=>(v k).2) ⟨i,by simp [s]⟩
    have e : (v j).1=(v i).1 := by simpa [s] using hj
    refine ⟨j,fun k=>⟨?_,?_⟩⟩
    · exact e.symm ▸ H k
    · intro ek; exact Hj k (by simp [s,ek.symm.trans e])
lemma mark_both {n : ℕ} (v : Fin n→X×ℝ) :
    v∈C (markOrder O) n ↔ project v∈C O n := (mark_great O v).and (mark_least O v)
variable (μ : Measure X) [IsProbabilityMeasure μ]
lemma project_mp (n : ℕ) : MeasurePreserving (project (X:=X) (n:=n)) (iid (μ.prod U) n) (iid μ n) :=
  iid_map _ _ measurePreserving_fst n
lemma a_mark (n : ℕ) : a (markOrder O) (μ.prod U) n=a O μ n := by
  unfold a
  rw [show G (markOrder O) n=project ⁻¹' G O n by ext v; exact mark_great O v]
  exact mp_real (project_mp μ n) (G_meas O n)
lemma b_mark (n : ℕ) : b (markOrder O) (μ.prod U) n=b O μ n := by
  unfold b
  rw [show L (markOrder O) n=project ⁻¹' L O n by ext v; exact mark_least O v]
  exact mp_real (project_mp μ n) (L_meas O n)
lemma c_mark (n : ℕ) : c (markOrder O) (μ.prod U) n=c O μ n := by
  unfold c
  rw [show C (markOrder O) n=project ⁻¹' C O n by ext v; exact mark_both O v]
  exact mp_real (project_mp μ n) (C_meas O n)
end
end ZR
