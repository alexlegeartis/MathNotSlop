import Endpoint
import VecJoint
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
lemma win_map_le (R : α→α→Prop) (S : β→β→Prop) (hS : MeasurableSet (relSet S))
    (f : α→β) (hf : MeasurePreserving f μ ν) (h : ∀ x y, R x y → S (f x) (f y)) (n : ℕ) :
    (iid μ n).real (win R n) ≤ (iid ν n).real (win S n) := by
  let g := fun z : Fin n→α => fun i => f (z i)
  have he : win R n ⊆ g ⁻¹' win S n := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,fun j hj => h _ _ (hi j hj)⟩
  have H := measureReal_mono (μ:=iid μ n) he
  rw [(iid_map μ ν f hf n).measureReal_preimage (win_meas S hS n).nullMeasurableSet] at H
  exact H
lemma win_map_eq (R : α→α→Prop) (S : β→β→Prop) (hS : MeasurableSet (relSet S))
    (f : α→β) (hf : MeasurePreserving f μ ν) (h : ∀ x y, R x y ↔ S (f x) (f y)) (n : ℕ) :
    (iid μ n).real (win R n) = (iid ν n).real (win S n) := by
  let g := fun z : Fin n→α => fun i => f (z i)
  have he : win R n = g ⁻¹' win S n := by
    ext z; simp only [win,mem_iUnion,tag,mem_setOf_eq,mem_preimage]
    constructor <;> rintro ⟨i,hi⟩
    · exact ⟨i,fun j hj => (h _ _).1 (hi j hj)⟩
    · exact ⟨i,fun j hj => (h _ _).2 (hi j hj)⟩
  rw [he,(iid_map μ ν f hf n).measureReal_preimage (win_meas S hS n).nullMeasurableSet]

variable {d : ℕ} (m : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)]
def coordLaw : Measure (Vec d) := Measure.pi m
instance coordProb : IsProbabilityMeasure (coordLaw m) := by unfold coordLaw; infer_instance

lemma proj_pair (m : Fin (d+2)→Measure ℝ) [∀ i,IsProbabilityMeasure (m i)]
    (i j : Fin (d+2)) (h : j≠i) :
    MeasurePreserving (fun x : Vec (d+2) => (x i,x j)) (coordLaw m) ((m i).prod (m j)) := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  have p1 := measurePreserving_piFinSuccAbove m i
  have p2 := measurePreserving_eval (fun l : Fin (d+1)=>m (i.succAbove l)) k
  exact ((MeasurePreserving.id (m i)).prod p2).comp p1

lemma coord_necessary (h : PositiveLower (leader (coordLaw m))) :
    ∀ i j : Fin d, ¬endpointAtom (m i) → ¬endpointAtom (m j) → i=j := by
  intro i j hi hj
  by_contra hij
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    cases d with
    | zero => exact hij (Fin.ext (by omega))
    | succ d =>
      have p := proj_pair m i j (Ne.symm hij)
      have H (n : ℕ) : leader (coordLaw m) n ≤
          (iid ((m i).prod (m j)) n).real
            (win (prodRel (fun x y : ℝ=>x≤y) (fun x y : ℝ=>x≤y)) n) :=
        win_map_le (coordLaw m) ((m i).prod (m j)) (@up (d+2)) _ (prodRel_meas scalar_le_meas scalar_le_meas)
          (fun x => (x i,x j)) p (fun x y hxy => ⟨hxy i,hxy j⟩) n
      apply two_no_leader (m i) (m j) hi hj
      obtain ⟨ε,hε,N,hN⟩ := h
      exact ⟨ε,hε,N,fun n hn=>(hN n hn).trans (H n)⟩

lemma all_end_atom (h : ∀ j,endpointAtom (m j)) :
    ∃ a : Vec d, 0<(coordLaw m).real {a} ∧ ∀ᵐ x ∂coordLaw m, x≤a := by
  choose a ha hp using h
  refine ⟨a,?_,?_⟩
  · have H : (coordLaw m).real {a} = ∏ j, (m j).real {a j} := by
      unfold coordLaw Measure.real
      rw [Measure.pi_singleton,ENNReal.toReal_prod]
    rw [H]
    exact Finset.prod_pos (fun j _ => hp j)
  · apply ae_all_iff.2
    intro j
    have H : ∀ᵐ x ∂m j, x≤a j := by
      have hh := measure_add_measure_compl (μ:=m j) (s:=Iic (a j)) measurableSet_Iic
      rw [ha j,compl_Iic,measure_univ] at hh
      have hzero : m j (Ioi (a j))=0 := by
        exact (ENNReal.add_right_inj (by norm_num : (1:ℝ≥0∞)≠∞)).mp (by simpa only [add_zero] using hh)
      rw [ae_iff]; simpa only [not_le] using (show m j {x|a j<x}=0 from hzero)
    exact (measurePreserving_eval m j).quasiMeasurePreserving.ae H

lemma coord_suff_one (m : Fin (d+1)→Measure ℝ) [∀ i,IsProbabilityMeasure (m i)]
    (e : Fin (d+1)) (h : ∀ j≠e,endpointAtom (m j)) :
    PositiveLower (leader (coordLaw m)) := by
  let mv : Fin d→Measure ℝ := fun j=>m (e.succAbove j)
  obtain ⟨a,ha,hae⟩ := all_end_atom mv (fun j => h _ (Fin.succAbove_ne _ _))
  have p := (Measure.measurePreserving_swap (μ:=m e) (ν:=coordLaw mv)).comp (measurePreserving_piFinSuccAbove m e)
  let f : Vec (d+1)→Vec d×ℝ := fun x=>(fun j=>x (e.succAbove j),x e)
  have H (n : ℕ) : leader (coordLaw m) n =
      (iid ((coordLaw mv).prod (m e)) n).real (win (prodRel (@up d) (fun x y : ℝ=>x≤y)) n) := by
    apply win_map_eq (coordLaw m) ((coordLaw mv).prod (m e)) (@up (d+1)) _
      (prodRel_meas up_meas scalar_le_meas) f p
    intro x y
    constructor
    · intro hxy; exact ⟨fun j=>hxy _,hxy e⟩
    · rintro ⟨h1,h2⟩ j
      by_cases hj : j=e
      · simpa [hj] using h2
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        exact h1 k
  refine ⟨(coordLaw mv).real {a},ha,1,?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  rw [H]
  exact finite_block_suff (coordLaw mv) (m e) (@up d) up_meas (fun x y : ℝ=>x≤y)
    scalar_le_meas scalar_has_max a hae k

theorem independent_upper :
    PositiveLower (leader (coordLaw m)) ↔ ∀ i j : Fin d, ¬endpointAtom (m i)→¬endpointAtom (m j)→i=j := by
  refine ⟨coord_necessary m,?_⟩
  intro h
  cases d with
  | zero =>
    refine ⟨1,by norm_num,1,?_⟩
    intro n hn
    have E : win (@up 0) n = univ := by
      ext z; simp only [mem_univ,iff_true]
      exact mem_iUnion.mpr ⟨⟨0,by omega⟩,fun j hj k=>Fin.elim0 k⟩
    rw [leader,E,probReal_univ]
  | succ d =>
    by_cases H : ∃ j,¬endpointAtom (m j)
    · obtain ⟨e,he⟩ := H
      exact coord_suff_one m e (fun j hj => by by_contra hn; exact hj (h j e hn he))
    · push_neg at H
      exact coord_suff_one m 0 (fun j _=>H j)

def lowerEndpointAtom (m : Measure ℝ) : Prop :=
  ∃ a : ℝ, m (Ici a)=1 ∧ 0<m.real {a}
def negMeasure (m : Measure ℝ) := m.map (fun x : ℝ=>-x)
instance negProb (m : Measure ℝ) [IsProbabilityMeasure m] : IsProbabilityMeasure (negMeasure m) :=
  Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
lemma neg_end_iff (m : Measure ℝ) : endpointAtom (negMeasure m) ↔ lowerEndpointAtom m := by
  have H (a : ℝ) : negMeasure m (Iic a)=m (Ici (-a)) := by
    rw [negMeasure,Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp [neg_le]
  have K (a : ℝ) : (negMeasure m).real {a}=m.real {-a} := by
    rw [Measure.real,negMeasure,Measure.map_apply measurable_neg (measurableSet_singleton a),Measure.real]
    congr 2; ext x; simp [neg_eq_iff_eq_neg]
  constructor <;> rintro ⟨a,ha,hp⟩
  · exact ⟨-a,(H a).symm.trans ha,by rwa [←K]⟩
  · exact ⟨-a,by simpa [H] using ha,by simpa [K] using hp⟩
lemma reflect_anti (n : ℕ) : antileader (coordLaw m) n =
    leader (coordLaw (fun j => negMeasure (m j))) n := by
  let f : Vec d→Vec d := fun x j=>-x j
  have mp : MeasurePreserving f (coordLaw m) (coordLaw (fun j=>negMeasure (m j))) := by
    refine ⟨measurable_pi_lambda _ (fun j => measurable_neg.comp (measurable_pi_apply j)),?_⟩
    exact Measure.pi_map_pi (fun j => measurable_neg.aemeasurable)
  exact win_map_eq (coordLaw m) (coordLaw (fun j=>negMeasure (m j))) (@down d) (@up d)
    up_meas f mp (fun x y => by change (∀ j,y j≤x j) ↔ (∀ j,-x j≤ -y j); simp) n
theorem independent_lower :
    PositiveLower (antileader (coordLaw m)) ↔ ∀ i j : Fin d,
      ¬lowerEndpointAtom (m i)→¬lowerEndpointAtom (m j)→i=j := by
  have H : antileader (coordLaw m)=leader (coordLaw (fun j=>negMeasure (m j))) := funext (reflect_anti m)
  rw [H,independent_upper]
  simp_rw [neg_end_iff]
end
end RRRZ
#print axioms RRRZ.independent_upper
#print axioms RRRZ.independent_lower
