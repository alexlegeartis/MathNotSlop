import Distinct
open MeasureTheory Set Finset Filter Function
open scoped ENNReal
namespace ZR
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (O : MOrder X) (P : MOrder Y)
def prodOrder : MOrder (X×Y) where
  rel x y := O.rel x.1 y.1 ∧ P.rel x.2 y.2
  refl x := ⟨O.refl _,P.refl _⟩
  trans h k := ⟨O.trans h.1 k.1,P.trans h.2 k.2⟩
  antisymm h k := Prod.ext (O.antisymm h.1 k.1) (P.antisymm h.2 k.2)
  meas := by
    change MeasurableSet ({z : (X×Y)×(X×Y) | O.rel z.1.1 z.2.1} ∩ {z | P.rel z.1.2 z.2.2})
    exact ((measurable_fst.fst.prodMk measurable_snd.fst) O.meas).inter
      ((measurable_fst.snd.prodMk measurable_snd.snd) P.meas)
def blocks {n : ℕ} (v : Fin n→X×Y) : (Fin n→X)×(Fin n→Y) := (fun i=>(v i).1,fun i=>(v i).2)
lemma blocks_mp (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (blocks (n:=n)) (iid (μ.prod ν) n) ((iid μ n).prod (iid ν n)) :=
  measurePreserving_arrowProdEquivProdArrow X Y (Fin n) (fun _=>μ) (fun _=>ν)
def chosen {n : ℕ} (i : Fin n) : Set (Fin n→X) := greatAt O i \ ⋃ j∈Set.Iio i,greatAt O j
lemma chosen_meas {n : ℕ} (i : Fin n) : MeasurableSet (chosen O i) :=
  (greatAt_meas O i).diff (MeasurableSet.iUnion fun j=>MeasurableSet.iUnion fun _=>greatAt_meas O j)
lemma chosen_disj {n : ℕ} : Pairwise (Disjoint on (chosen O : Fin n→_)) := by
  intro i j hij
  change Disjoint (chosen O i) (chosen O j)
  rw [Set.disjoint_left]
  intro v hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact hj.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hi.1⟩⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨h,hj.1⟩⟩)
lemma chosen_union (n : ℕ) : (⋃ i,chosen O i)=G O n := by
  classical
  ext v
  simp only [G,mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i,hi.1⟩
  · rintro ⟨i,hi⟩
    let s := Finset.univ.filter fun j : Fin n => v∈greatAt O j
    have hs : s.Nonempty := ⟨i,by simp [s,hi]⟩
    let j := s.min' hs
    have hj : v∈greatAt O j := by simpa [s,j] using s.min'_mem hs
    refine ⟨j,hj,?_⟩
    intro h
    rcases mem_iUnion.mp h with ⟨k,hk⟩
    rcases mem_iUnion.mp hk with ⟨hkj,hkv⟩
    have hle : j≤k := Finset.min'_le s k (by simp [s,hkv])
    exact (not_lt_of_ge hle) hkj
def topEvent {n : ℕ} (i : Fin n) (t : Y) : Set (Fin n→Y) := {v | v i=t ∧ ∀ j,P.rel (v j) t}
include P in
lemma singleton_meas (t : Y) : MeasurableSet ({t} : Set Y) := by
  change MeasurableSet ((fun y : Y=>(y,t)) ⁻¹' {z : Y×Y | z.1=z.2})
  exact (measurable_id.prodMk measurable_const) (diagonal_meas P)
lemma topEvent_meas {n : ℕ} (i : Fin n) (t : Y) : MeasurableSet (topEvent P i t) := by
  rw [show topEvent P i t = (fun v : Fin n→Y=>v i) ⁻¹' {t} ∩ ⋂ j, (fun v : Fin n→Y=>v j) ⁻¹' below P t by ext; simp [topEvent,below]]
  exact ((measurable_pi_apply i) (singleton_meas P t)).inter (MeasurableSet.iInter fun j=>(measurable_pi_apply j) (below_meas P t))
lemma topEvent_prob (ν : Measure Y) [IsProbabilityMeasure ν] {n : ℕ} (i : Fin n) (t : Y)
    (ht : ∀ᵐ y ∂ν,P.rel y t) : (iid ν n).real (topEvent P i t)=ν.real {t} := by
  have H : ∀ᵐ v ∂iid ν n, ∀ j,P.rel (v j) t := ae_all_iff.mpr fun j=>
    (measurePreserving_eval (fun _ : Fin n=>ν) j).quasiMeasurePreserving.ae ht
  have E : topEvent P i t =ᵐ[iid ν n] (fun v : Fin n→Y=>v i) ⁻¹' {t} := by
    filter_upwards [H] with v hv
    apply propext
    change (v i=t ∧ ∀ j,P.rel (v j) t) ↔ v i=t
    exact ⟨And.left,fun h=>⟨h,hv⟩⟩
  unfold Measure.real
  rw [measure_congr E]
  exact congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : Fin n=>ν) i).measure_preimage (singleton_meas P t).nullMeasurableSet)
/-- An independent block with greatest support atom boosts the other block's leader probability by its atom mass. -/
theorem block_lower (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) (t : Y) (ht : ∀ᵐ y ∂ν,P.rel y t) :
    a O μ n * ν.real {t} ≤ a (prodOrder O P) (μ.prod ν) n := by
  let E (i : Fin n) := chosen O i ×ˢ topEvent P i t
  have hm (i : Fin n) : MeasurableSet (E i) := (chosen_meas O i).prod (topEvent_meas P i t)
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    intro v hi hj
    exact Set.disjoint_left.mp (chosen_disj O hij) hi.1 hj.1
  have HE : ((iid μ n).prod (iid ν n)).real (⋃ i,E i) = a O μ n * ν.real {t} := by
    rw [measureReal_iUnion_fintype hd hm]
    simp only [E,measureReal_prod_prod,topEvent_prob P ν _ _ ht,← Finset.sum_mul]
    rw [←measureReal_iUnion_fintype (chosen_disj O) (chosen_meas O),chosen_union]
    rfl
  have H : blocks ⁻¹' (⋃ i,E i) ⊆ G (prodOrder O P) n := by
    intro v hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    apply mem_iUnion.mpr
    refine ⟨i,fun j=>⟨?_,?_⟩⟩
    · exact hi.1.1 j
    · have htop : (v i).2=t := hi.2.1
      exact htop.symm ▸ hi.2.2 j
  have B := measureReal_mono (μ:=iid (μ.prod ν) n) H
  rw [mp_real (blocks_mp μ ν n) (MeasurableSet.iUnion hm),HE] at B
  exact B
lemma real_great (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0<n) : a realOrder μ n=1 := by
  classical
  have H : G realOrder n=univ := by
    ext v; simp only [G,mem_iUnion,mem_univ,iff_true]
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) v ⟨⟨0,hn⟩,mem_univ _⟩
    exact ⟨i,fun j=>hi j (mem_univ _)⟩
  simp [a,H,Measure.real]
end
end ZR
