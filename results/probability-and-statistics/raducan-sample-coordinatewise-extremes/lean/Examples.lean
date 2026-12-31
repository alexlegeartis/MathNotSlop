import ProductVec
import Mathlib.MeasureTheory.Measure.Support
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal Topology
local instance (p : Prop) : Decidable p := Classical.propDecidable p
def half : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹
def endpointPoint (k : ℕ) : ℝ := 1-1/((k:ℝ)+1)
def endpointLaw : Measure ℝ :=
  half • Measure.dirac 1 + Measure.sum (fun k : ℕ => half^(k+2) • Measure.dirac (endpointPoint k))
lemma half_pos : 0<half := by norm_num [half]
lemma half_top : half≠∞ := by simp [half]
lemma half_sum : ∑' k : ℕ, half^(k+2) = half := by
  simp_rw [pow_add]
  rw [ENNReal.tsum_mul_right]
  unfold half
  rw [ENNReal.tsum_geometric_two]
  rw [pow_two,←mul_assoc,ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠∞),one_mul]
lemma half_add_half : half+half=1 := by
  rw [←two_mul,half,ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠∞)]
lemma endpointPoint_lt (k : ℕ) : endpointPoint k < 1 := by
  unfold endpointPoint
  exact sub_lt_self _ (by positivity)
lemma endpoint_law_Iic : endpointLaw (Iic 1)=1 := by
  unfold endpointLaw
  rw [Measure.add_apply,Measure.smul_apply,Measure.sum_apply _ measurableSet_Iic]
  have E (k : ℕ) : (Measure.dirac (endpointPoint k)) (Iic 1)=1 :=
    Measure.dirac_apply_of_mem (endpointPoint_lt k).le
  rw [Measure.dirac_apply_of_mem (show (1:ℝ)∈Iic 1 from mem_Iic.mpr le_rfl)]
  simp_rw [Measure.smul_apply,E,smul_eq_mul,mul_one]
  rw [half_sum,half_add_half]
instance endpointLawProb : IsProbabilityMeasure endpointLaw where
  measure_univ := by
    apply le_antisymm
    · unfold endpointLaw
      rw [Measure.add_apply,Measure.smul_apply,Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.dirac_apply_of_mem (mem_univ _),Measure.smul_apply,smul_eq_mul,mul_one,half_sum]
      rw [half_add_half]
    · exact endpoint_law_Iic ▸ measure_mono (subset_univ (Iic (1:ℝ)))
lemma endpoint_atom : endpointAtom endpointLaw := by
  refine ⟨1,endpoint_law_Iic,?_⟩
  have H : half ≤ endpointLaw {1} := by
    unfold endpointLaw
    rw [Measure.add_apply,Measure.smul_apply]
    simp
  exact ENNReal.toReal_pos (ne_of_gt (half_pos.trans_le H)) (measure_ne_top _ _)
lemma endpoint_atom_point (k : ℕ) : 0 < endpointLaw {endpointPoint k} := by
  have h := Measure.le_sum (fun k : ℕ => half^(k+2) • Measure.dirac (endpointPoint k)) k
  have H : half^(k+2) ≤ endpointLaw {endpointPoint k} := by
    have H := h {endpointPoint k}
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_singleton _),smul_eq_mul,mul_one] at H
    exact H.trans (by unfold endpointLaw; exact le_add_left le_rfl)
  exact (ENNReal.pow_pos half_pos _).trans_le H
lemma endpoint_points_inj : Function.Injective endpointPoint := by
  intro i j h
  unfold endpointPoint at h
  have hi : 0<(i:ℝ)+1 := by positivity
  have hj : 0<(j:ℝ)+1 := by positivity
  have he : 1/((i:ℝ)+1)=1/((j:ℝ)+1) := by linarith
  have H := (div_eq_div_iff hi.ne' hj.ne').1 he
  have H' : (i:ℝ)=(j:ℝ) := by linarith
  exact_mod_cast H'
lemma infinite_atoms : Set.Infinite {x : ℝ | 0<endpointLaw {x}} :=
  (Set.infinite_range_of_injective endpoint_points_inj).mono
    (by rintro _ ⟨k,rfl⟩; exact endpoint_atom_point k)

lemma endpoint_infinite_support : Set.Infinite (endpointLaw.support) := by
  apply infinite_atoms.mono
  intro x hx
  rw [Measure.mem_support_iff_forall]
  intro U hU
  exact hx.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (m : Measure α) [IsProbabilityMeasure m]
lemma leader_atom_lower (R : α→α→Prop) (a : α) (ha : ∀ᵐ x ∂m,R x a) (n : ℕ) :
    1-(1-m.real {a})^n ≤ (iid m n).real (win R n) := by
  let A : Set (Fin n→α) := (Set.pi univ (fun _=> ({a}:Set α)ᶜ))ᶜ
  have hA : (iid m n).real A = 1-(1-m.real {a})^n := by
    unfold A
    rw [measureReal_compl (MeasurableSet.univ_pi (fun _=> (measurableSet_singleton a).compl)),probReal_univ]
    congr 1
    unfold iid Measure.real
    rw [Measure.pi_pi]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    rw [← Measure.real,measureReal_compl (measurableSet_singleton a),probReal_univ]
    rfl
  have H : ∀ᵐ z ∂iid m n, z∈A→z∈win R n := by
    filter_upwards [coord_ae m ha n] with z hz hA'
    have h : ∃ i,z i=a := by
      by_contra hn
      push_neg at hn
      exact hA' (fun i _=>hn i)
    obtain ⟨i,hi⟩ := h
    exact mem_iUnion.mpr ⟨i,fun j _=>by rw [hi]; exact hz j⟩
  rw [←hA]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae H)
lemma leader_atom_strong (R : α→α→Prop) (a : α) (ha : ∀ᵐ x ∂m,R x a)
    (hp : 0<m.real {a}) : Tendsto (fun n => (iid m n).real (win R n)) atTop (𝓝 1) := by
  have H := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤1-m.real {a} from sub_nonneg.mpr measureReal_le_one)
    (by linarith : 1-m.real {a}<1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ => 1-(1-m.real {a})^n) atTop (𝓝 1) by simpa using tendsto_const_nhds.sub H)
    tendsto_const_nhds
  · exact leader_atom_lower m R a ha
  · exact fun _=>measureReal_le_one

theorem bounded_infinite_counterexample :
    Set.Infinite (endpointLaw.support) ∧
    Tendsto (fun n => (iid (endpointLaw.prod endpointLaw) n).real
      (win (prodRel (fun x y : ℝ=>x≤y) (fun x y : ℝ=>x≤y)) n)) atTop (𝓝 1) := by
  refine ⟨endpoint_infinite_support,?_⟩
  have E : ∀ᵐ x ∂endpointLaw,x≤1 := by
    have H := measure_add_measure_compl (μ:=endpointLaw) (s:=Iic 1) measurableSet_Iic
    rw [endpoint_law_Iic,compl_Iic,measure_univ] at H
    have H' : endpointLaw (Ioi 1)=0 := (ENNReal.add_right_inj (by norm_num : (1:ℝ≥0∞)≠∞)).mp (by simpa only [add_zero] using H)
    rw [ae_iff]; simpa only [not_le] using (show endpointLaw {x|1<x}=0 from H')
  have e1 := (measurePreserving_fst (μ:=endpointLaw) (ν:=endpointLaw)).quasiMeasurePreserving.ae E
  have e2 := (measurePreserving_snd (μ:=endpointLaw) (ν:=endpointLaw)).quasiMeasurePreserving.ae E
  apply leader_atom_strong (endpointLaw.prod endpointLaw) _ ((1:ℝ),(1:ℝ))
  · filter_upwards [e1,e2] with z h1 h2 using ⟨h1,h2⟩
  · have H : ({((1:ℝ),(1:ℝ))}:Set (ℝ×ℝ)) = ({1}:Set ℝ) ×ˢ {1} := by ext z; simp
    rw [H,measureReal_prod_prod]
    have Hp : 0<endpointLaw.real {1} := by
      have hh : half ≤ endpointLaw {1} := by unfold endpointLaw; rw [Measure.add_apply,Measure.smul_apply]; simp
      exact ENNReal.toReal_pos (ne_of_gt (half_pos.trans_le hh)) (measure_ne_top _ _)
    positivity
end
end RRRZ
#print axioms RRRZ.bounded_infinite_counterexample
