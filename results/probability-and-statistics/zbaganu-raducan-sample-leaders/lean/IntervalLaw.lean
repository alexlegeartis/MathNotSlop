import TypeLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Group.Measure

section
-- Previously UniformParam.lean; section keeps its local opens independent.
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace ZR
noncomputable section
def uniform01 : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure uniform01 := ⟨by simp [uniform01,Real.volume_Ioc]⟩
lemma uniform01_closed : uniform01=volume.restrict (Icc 0 1) := restrict_Ioc_eq_restrict_Icc
def branch (i : Fin 3) : Set ℝ := Ioc ((i.val:ℝ)/3) (((i.val:ℝ)+1)/3)
def combine (z : Fin 3×ℝ) : ℝ := (4*z.2+(z.1.val:ℝ))/3
lemma combine_meas : Measurable combine := by
  unfold combine
  exact ((measurable_const.mul measurable_snd).add ((measurable_of_countable (fun i : Fin 3=>(i.val:ℝ))).comp measurable_fst)).div_const _
lemma branch_meas (i : Fin 3) : MeasurableSet (branch i) := measurableSet_Ioc
lemma branch_affine (i : Fin 3) (S : Set ℝ) (hs : MeasurableSet S) :
    radU ((fun r=>combine (i,r)) ⁻¹' S)=3*volume (S ∩ branch i) := by
  have hm : Measurable (fun r : ℝ=>combine (i,r)) := combine_meas.comp (measurable_const.prodMk measurable_id)
  unfold radU
  rw [Measure.smul_apply,Measure.restrict_apply (hm hs)]
  have E : ((fun r=>combine (i,r)) ⁻¹' S) ∩ Ioc 0 (1/4) =
      (fun r : ℝ=>(4/3:ℝ)*r) ⁻¹' ((fun x : ℝ=>x+(i.val:ℝ)/3) ⁻¹' (S∩branch i)) := by
    ext r
    change (combine (i,r) ∈ S ∧ 0<r ∧ r≤1/4) ↔
      (4/3*r+(i.val:ℝ)/3 ∈ S ∧ (i.val:ℝ)/3<4/3*r+(i.val:ℝ)/3 ∧ 4/3*r+(i.val:ℝ)/3≤((i.val:ℝ)+1)/3)
    rw [show combine (i,r)=4/3*r+(i.val:ℝ)/3 by unfold combine; ring]
    constructor <;> intro H <;> exact ⟨H.1,by linarith [H.2.1],by linarith [H.2.2]⟩
  change (4:ℝ≥0∞)*volume (((fun r=>combine (i,r)) ⁻¹' S) ∩ Ioc 0 (1/4)) = _
  rw [E,Real.volume_preimage_mul_left (by norm_num : (4/3:ℝ)≠0),measure_preimage_add_right,←mul_assoc]
  have he : (4:ℝ≥0∞)*ENNReal.ofReal |((4/3:ℝ)⁻¹)|=3 := by
    rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  rw [he]
lemma branch_partition : (⋃ i : Fin 3,branch i)=Ioc 0 1 := by
  ext r
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    have h1 : (0:ℝ) ≤ (i.val:ℝ) := by positivity
    have h2 : (i.val:ℝ)≤2 := by exact_mod_cast (show i.val≤2 by omega)
    change (i.val:ℝ)/3<r ∧ r≤((i.val:ℝ)+1)/3 at hi
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  · intro h
    by_cases h1 : r≤1/3
    · exact ⟨0,by norm_num [branch]; exact ⟨h.1,h1⟩⟩
    by_cases h2 : r≤2/3
    · refine ⟨1,?_⟩; norm_num [branch]; exact ⟨lt_of_not_ge h1,h2⟩
    · refine ⟨2,?_⟩; norm_num [branch]; exact ⟨lt_of_not_ge h2,h.2⟩
lemma branch_disj : Pairwise (Disjoint on branch) := by
  intro i j hij
  change Disjoint (branch i) (branch j)
  rw [Set.disjoint_left]
  intro x hi hj
  change (i.val:ℝ)/3<x ∧ x≤((i.val:ℝ)+1)/3 at hi
  change (j.val:ℝ)/3<x ∧ x≤((j.val:ℝ)+1)/3 at hj
  rcases lt_or_gt_of_ne hij with h|h
  · have H : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    linarith [hi.2,hj.1]
  · have H : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    linarith [hj.2,hi.1]
lemma combine_mp : MeasurePreserving combine typeLaw uniform01 := by
  refine ⟨combine_meas,?_⟩
  ext S hs
  rw [Measure.map_apply combine_meas hs,typeLaw,Measure.prod_apply (combine_meas hs),typeU,
    lintegral_smul_measure,lintegral_count,tsum_fintype]
  change (1/3:ℝ≥0∞)*(∑ i : Fin 3,radU ((fun r=>combine (i,r)) ⁻¹' S)) = uniform01 S
  simp_rw [branch_affine _ S hs,←Finset.mul_sum,←mul_assoc]
  have h3 : (1/3:ℝ≥0∞)*3=1 := by rw [one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [h3,one_mul]
  have HD : Pairwise (Disjoint on fun i=>S ∩ branch i) := fun i j h=>
    (branch_disj h).mono inter_subset_right inter_subset_right
  have Hsum : (∑ i : Fin 3, volume (S ∩ branch i)) = ∑' i : Fin 3, volume (S ∩ branch i) := by symm; exact tsum_fintype (fun i : Fin 3 => volume (S ∩ branch i))
  rw [Hsum,←measure_iUnion HD (fun i=>hs.inter (branch_meas i)),←Set.inter_iUnion,branch_partition,uniform01,Measure.restrict_apply hs]
def parameter (u : ℝ) : Fin 3×ℝ := if u≤1/3 then (0,3*u/4) else if u≤2/3 then (1,(3*u-1)/4) else (2,(3*u-2)/4)
lemma parameter_meas : Measurable parameter := by
  unfold parameter
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop)
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
lemma parameter_combine (z : Fin 3×ℝ) (hz : z.2∈Ioc (0:ℝ) (1/4)) : parameter (combine z)=z := by
  obtain ⟨i,r⟩ := z
  have hr : 0<r ∧ r≤1/4 := hz
  fin_cases i
  · change parameter (combine (0,r))=(0,r)
    have H : combine (0,r)≤1/3 := by unfold combine; norm_num; linarith [hr.2]
    rw [parameter,if_pos H]
    congr 1 <;> norm_num [combine] <;> ring
  · change parameter (combine (1,r))=(1,r)
    have H1 : ¬combine (1,r)≤1/3 := by unfold combine; norm_num; linarith [hr.1]
    have H2 : combine (1,r)≤2/3 := by unfold combine; norm_num; linarith [hr.2]
    rw [parameter,if_neg H1,if_pos H2]
    congr 1 <;> norm_num [combine] <;> ring
  · change parameter (combine (2,r))=(2,r)
    have H1 : ¬combine (2,r)≤1/3 := by unfold combine; norm_num; linarith [hr.1]
    have H2 : ¬combine (2,r)≤2/3 := by unfold combine; norm_num; linarith [hr.1]
    rw [parameter,if_neg H1,if_neg H2]
    congr 1 <;> norm_num [combine] <;> ring
lemma parameter_mp : MeasurePreserving parameter uniform01 typeLaw := by
  refine ⟨parameter_meas,?_⟩
  rw [←combine_mp.map_eq,Measure.map_map parameter_meas combine_meas]
  have H : parameter ∘ combine =ᵐ[typeLaw] id := by
    filter_upwards [typeLaw_ae] with z hz
    exact parameter_combine z hz
  rw [Measure.map_congr H,Measure.map_id]
end
end ZR
end

section
-- Previously Injection.lean; section keeps its local opens independent.
open MeasureTheory Set Filter Function LeadersScalar
namespace ZR
noncomputable section
def curve (u : ℝ) := point (parameter u)
lemma curve_meas : Measurable curve := point_meas.comp parameter_meas
lemma curve_law : uniform01.map curve = segLaw := by
  change Measure.map (point ∘ parameter) uniform01 = Measure.map point typeLaw
  rw [←Measure.map_map point_meas parameter_meas,parameter_mp.map_eq]
lemma parameter_dom {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    (parameter u).2∈Icc (0:ℝ) (1/4) ∧ combine (parameter u)=u := by
  unfold parameter
  split
  · rename_i h; change (3*u/4∈Icc (0:ℝ) (1/4)) ∧ combine (0,3*u/4)=u
    refine ⟨⟨by linarith [hu.1],by linarith⟩,?_⟩; norm_num [combine] <;> ring
  · rename_i h
    split
    · rename_i h'; push_neg at h
      refine ⟨⟨by change 0≤(3*u-1)/4; linarith,by change (3*u-1)/4≤1/4; linarith⟩,?_⟩
      norm_num [combine] <;> ring
    · rename_i h'; push_neg at h'
      refine ⟨⟨by change 0≤(3*u-2)/4; linarith,by change (3*u-2)/4≤1/4; linarith [hu.2]⟩,?_⟩
      norm_num [combine] <;> ring
lemma point_inj {x y : Fin 3×ℝ} (hx : x.2∈Icc (0:ℝ) (1/4)) (hy : y.2∈Icc (0:ℝ) (1/4)) (H : point x=point y) : x=y := by
  rcases x with ⟨i,r⟩; rcases y with ⟨j,s⟩
  have hr : 0≤r ∧ r≤1/4 := hx
  have hs : 0≤s ∧ s≤1/4 := hy
  fin_cases i <;> fin_cases j <;> norm_num [point,LeadersScalar.A,LeadersScalar.B,LeadersScalar.C,Prod.mk.injEq] at H ⊢ <;> (try rcases H with ⟨h₁,h₂⟩) <;> linarith [hr.1,hr.2,hs.1,hs.2]
lemma curve_injective : Set.InjOn curve (Icc 0 1) := by
  intro u hu v hv H
  have E := point_inj (parameter_dom hu).1 (parameter_dom hv).1 H
  exact (parameter_dom hu).2.symm.trans ((congrArg combine E).trans (parameter_dom hv).2)
lemma curve_bounded (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    (curve u).1∈Icc (0:ℝ) 1 ∧ (curve u).2∈Icc (0:ℝ) 1 := by
  have H := (parameter_dom hu).1
  unfold curve
  generalize parameter u=z at H ⊢
  rcases z with ⟨i,r⟩
  have hr : 0≤r ∧ r≤1/4 := H
  fin_cases i
  · change (1-r)∈Icc (0:ℝ) 1 ∧ (1-r)∈Icc (0:ℝ) 1
    exact ⟨⟨by linarith [hr.2],by linarith [hr.1]⟩,⟨by linarith [hr.2],by linarith [hr.1]⟩⟩
  · change r∈Icc (0:ℝ) 1 ∧ r∈Icc (0:ℝ) 1
    exact ⟨⟨hr.1,by linarith [hr.2]⟩,⟨hr.1,by linarith [hr.2]⟩⟩
  · change (1-r)∈Icc (0:ℝ) 1 ∧ r∈Icc (0:ℝ) 1
    exact ⟨⟨by linarith [hr.2],by linarith [hr.1]⟩,⟨hr.1,by linarith [hr.2]⟩⟩
end
end ZR
end
