import Block
import Moments
import Subseq
import Tails
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Support

section
-- Previously PairUpper.lean; section keeps its local opens independent.
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ZR
noncomputable section
variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
def maxMoment (n : ℕ) : ℝ := ∫ y,p realOrder ν y^(n-1) ∂ν
lemma maxMoment_nonneg (n : ℕ) : 0≤maxMoment ν n := integral_nonneg fun y=>pow_nonneg (p_bounds realOrder ν y).1 _
lemma pair_bound (n : ℕ) (hn : 0<n) (t : ℝ) :
    a pairOrder (μ.prod ν) n≤(1-μ.real (Ioi t))^n+(n:ℝ)*μ.real (Ioi t)*maxMoment ν n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let A : Set ((Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)) := {v : Fin (k+1)→ℝ | ∀ i,v i≤t} ×ˢ (Set.univ : Set (Fin (k+1)→ℝ))
  let E (i : Fin (k+1)) : Set ((Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)) :=
    ((fun x : Fin (k+1)→ℝ=>x i) ⁻¹' Ioi t) ×ˢ greatAt realOrder i
  have hA : MeasurableSet A := by
    apply MeasurableSet.prod _ MeasurableSet.univ
    rw [show {v : Fin (k+1)→ℝ | ∀ i,v i≤t} = ⋂ i : Fin (k+1), (fun v : Fin (k+1)→ℝ=>v i) ⁻¹' Iic t by ext; simp]
    exact MeasurableSet.iInter fun i=>measurable_pi_apply i measurableSet_Iic
  have hE (i : Fin (k+1)) : MeasurableSet (E i) := ((measurable_pi_apply i) measurableSet_Ioi).prod (greatAt_meas realOrder i)
  have incl : G pairOrder (k+1) ⊆ blocks ⁻¹' (A ∪ ⋃ i,E i) := by
    intro v hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    by_cases ht : ∀ j : Fin (k+1),(v j).1≤t
    · exact Or.inl ⟨ht,mem_univ _⟩
    · push_neg at ht
      obtain ⟨j,hj⟩ := ht
      have H : t<(v i).1 := hj.trans_le (hi j).1
      exact Or.inr (mem_iUnion.mpr ⟨i,H,fun j=>(hi j).2⟩)
  have H := measureReal_mono (μ:=iid (μ.prod ν) (k+1)) incl
  rw [mp_real (blocks_mp μ ν (k+1)) (hA.union (MeasurableSet.iUnion hE))] at H
  have hAeq : ((iid μ (k+1)).prod (iid ν (k+1))).real A=(μ.real (Iic t))^(k+1) := by
    unfold A
    rw [measureReal_prod_prod]
    change (iid μ (k+1)).real {v | ∀ i,v i∈Iic t} * _ = _
    rw [iid_all μ]
    simp [Measure.real]
  have hEeq (i : Fin (k+1)) : ((iid μ (k+1)).prod (iid ν (k+1))).real (E i)=μ.real (Ioi t)*maxMoment ν (k+1) := by
    unfold E maxMoment
    have mp : MeasurePreserving (fun x : Fin (k+1)→ℝ => x i) (iid μ (k+1)) μ := measurePreserving_eval (fun _ : Fin (k+1)=>μ) i
    rw [measureReal_prod_prod,mp_real mp measurableSet_Ioi]
    rw [great_single realOrder ν]
    simp
  have H1 := measureReal_union_le (μ:=(iid μ (k+1)).prod (iid ν (k+1))) A (⋃ i,E i)
  have H2 := measureReal_iUnion_fintype_le (μ:=(iid μ (k+1)).prod (iid ν (k+1))) E
  rw [hAeq] at H1
  simp only [hEeq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H2
  have hc : μ.real (Iic t)=1-μ.real (Ioi t) := by
    rw [←compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi]
  rw [hc] at H1
  unfold a
  have H2' : ((iid μ (k+1)).prod (iid ν (k+1))).real (⋃ i,E i) ≤ ((k+1:ℕ):ℝ)*μ.real (Ioi t)*maxMoment ν (k+1) := H2.trans_eq (by ring)
  exact H.trans (H1.trans (add_le_add (le_refl _) H2'))
lemma maxMoment_zero (hν : ¬ TopAtom ν) : Tendsto (maxMoment ν) atTop (𝓝 0) := by
  have H := (tail_law (μ:=ν) hν).1
  have ht : Tendsto (fun n : ℕ=>n-1) atTop atTop := by
    refine tendsto_atTop.2 fun m=>?_ 
    filter_upwards [eventually_ge_atTop (m+1)] with n hn; omega
  have D := tendsto_integral_of_dominated_convergence (μ:=ν)
    (F:=fun n y=>p realOrder ν y^(n-1)) (f:=fun _=>0) (fun _=>1)
    (fun n=>((p_meas realOrder ν).pow_const _).aestronglyMeasurable) (integrable_const 1)
    (fun n=>Filter.Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (p_bounds realOrder ν y).1 _)]; exact pow_le_one₀ (p_bounds realOrder ν y).1 (p_bounds realOrder ν y).2)
    (by filter_upwards [H] with y hy
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (p_bounds realOrder ν y).1 (show p realOrder ν y<1 from hy)).comp ht)
  change Tendsto (fun n : ℕ=>∫ y,p realOrder ν y^(n-1) ∂ν) atTop (𝓝 0)
  simpa only [integral_zero] using D
lemma pair_noTop (hμ : ¬TopAtom μ) (hν : ¬TopAtom ν) : liminf (a pairOrder (μ.prod ν)) atTop≤0 := by
  obtain ⟨_,t,hp,ht⟩ := tail_law (μ:=μ) hμ
  exact LeadersScalar.no_top (fun n=>(a_bounds pairOrder (μ.prod ν) n).1) (maxMoment_nonneg ν)
    (maxMoment_zero ν hν) ht hp (fun j=>(prob_bounds μ (Ioi (t j))).2)
    (fun j n hn=>pair_bound μ ν n hn (t j))
end
end ZR
end

section
-- Previously Coordinates.lean; section keeps its local opens independent.
open MeasureTheory Set Filter Topology Finset
open scoped ENNReal
namespace ZR
noncomputable section
def coordLaw {d : ℕ} (ν : Fin d→Measure ℝ) : Measure (Fin d→ℝ) := Measure.pi ν
instance {d : ℕ} (ν : Fin d→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] : IsProbabilityMeasure (coordLaw ν) := by unfold coordLaw; infer_instance
lemma coordPair_mp {d : ℕ} (ν : Fin d→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] {i j : Fin d} (hij : i≠j) :
    MeasurePreserving (fun x : Fin d→ℝ=>(x i,x j)) (coordLaw ν) ((ν i).prod (ν j)) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    exact (mp_prod (MeasurePreserving.id (ν i)) (measurePreserving_eval (fun l=>ν (i.succAbove l)) k)).comp
      (measurePreserving_piFinSuccAbove ν i)
lemma coord_pair_bound {d : ℕ} (ν : Fin d→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] {i j : Fin d} (hij : i≠j) (n : ℕ) :
    a (coordOrder d) (coordLaw ν) n≤a pairOrder ((ν i).prod (ν j)) n := by
  let f := fun (x : Fin d→ℝ)=>(x i,x j)
  have hf := iid_map _ _ (coordPair_mp ν hij) n
  have H : G (coordOrder d) n ⊆ (fun v i=>f (v i)) ⁻¹' G pairOrder n := by
    intro v hv
    obtain ⟨k,hk⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨k,fun l=>⟨hk l i,hk l j⟩⟩
  have B := measureReal_mono (μ:=iid (coordLaw ν) n) H
  rw [mp_real hf (G_meas pairOrder n)] at B
  exact B
lemma coord_positive_pair {d : ℕ} (ν : Fin d→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (ha : 0<liminf (a (coordOrder d) (coordLaw ν)) atTop) :
    ∀ i j, i≠j→TopAtom (ν i) ∨ TopAtom (ν j) := by
  intro i j hij
  by_contra! h
  have hb : (atTop : Filter ℕ).IsBoundedUnder (·≥·) (a (coordOrder d) (coordLaw ν)) := isBoundedUnder_of ⟨0,fun n=>(a_bounds _ _ n).1⟩
  have hu : (atTop : Filter ℕ).IsBoundedUnder (·≤·) (a pairOrder ((ν i).prod (ν j))) := isBoundedUnder_of ⟨1,fun n=>(a_bounds _ _ n).2⟩
  have H := liminf_le_liminf (Filter.Eventually.of_forall (coord_pair_bound ν hij)) hb hu.isCoboundedUnder_flip
  exact (not_le_of_gt ha) (H.trans (pair_noTop (ν i) (ν j) h.1 h.2))
lemma coord_to_blocks {d : ℕ} (ν : Fin (d+1)→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (i : Fin (d+1)) (n : ℕ) :
    a (coordOrder (d+1)) (coordLaw ν) n =
      a (prodOrder realOrder (coordOrder d)) ((ν i).prod (coordLaw (fun j=>ν (i.succAbove j)))) n := by
  let f := split1 (X:=ℝ) i
  have hf : MeasurePreserving f (coordLaw ν) ((ν i).prod (coordLaw (fun j=>ν (i.succAbove j)))) :=
    measurePreserving_piFinSuccAbove ν i
  have H : G (coordOrder (d+1)) n = (fun v k=>f (v k)) ⁻¹' G (prodOrder realOrder (coordOrder d)) n := by
    ext v
    simp only [G,mem_iUnion,Set.mem_preimage]
    apply exists_congr
    intro k
    change (∀ l,∀ j,v l j≤v k j) ↔ (∀ l,v l i≤v k i ∧ ∀ j,v l (i.succAbove j)≤v k (i.succAbove j))
    exact forall_congr' fun l=>i.forall_iff_succAbove
  unfold a
  rw [H,mp_real (iid_map _ _ hf n) (G_meas _ n)]
lemma tail_atom {d : ℕ} (ν : Fin (d+1)→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (i : Fin (d+1))
    (ht : ∀ j, j≠i→TopAtom (ν j)) :
    ∃ t : Fin d→ℝ, (∀ᵐ v ∂coordLaw (fun j=>ν (i.succAbove j)),v≤t) ∧
      0<(coordLaw (fun j=>ν (i.succAbove j))).real {t} := by
  classical
  have H : ∀ j : Fin d, ∃ t : ℝ,(∀ᵐ y ∂ν (i.succAbove j),y≤t) ∧ 0<(ν (i.succAbove j)).real {t} :=
    fun j=>ht _ (Fin.succAbove_ne i j)
  choose t h₁ h₂ using H
  refine ⟨t,?_ ,?_⟩
  · change ∀ᵐ v ∂coordLaw (fun j=>ν (i.succAbove j)),∀ j,v j≤t j
    exact ae_all_iff.mpr fun j=>(measurePreserving_eval (fun j=>ν (i.succAbove j)) j).quasiMeasurePreserving.ae (h₁ j)
  · unfold coordLaw Measure.real
    rw [Measure.pi_singleton,ENNReal.toReal_prod]
    exact Finset.prod_pos fun j _=>h₂ j
lemma coord_positive_of_exception {d : ℕ} (ν : Fin (d+1)→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (i : Fin (d+1))
    (ht : ∀ j, j≠i→TopAtom (ν j)) : 0<liminf (a (coordOrder (d+1)) (coordLaw ν)) atTop := by
  obtain ⟨t,htop,hp⟩ := tail_atom ν i ht
  let ρ := coordLaw (fun j=>ν (i.succAbove j))
  have hu : (atTop : Filter ℕ).IsBoundedUnder (·≤·) (a (coordOrder (d+1)) (coordLaw ν)) := isBoundedUnder_of ⟨1,fun n=>(a_bounds _ _ n).2⟩
  refine hp.trans_le (le_liminf_of_le hu.isCoboundedUnder_flip ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have B := block_lower realOrder (coordOrder d) (ν i) ρ n t htop
  rw [real_great (ν i) hn,one_mul] at B
  rw [coord_to_blocks ν i n]
  exact B
lemma coord_zero (ν : Fin 0→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] :
    0<liminf (a (coordOrder 0) (coordLaw ν)) atTop := by
  have hu : (atTop : Filter ℕ).IsBoundedUnder (·≤·) (a (coordOrder 0) (coordLaw ν)) := isBoundedUnder_of ⟨1,fun n=>(a_bounds _ _ n).2⟩
  refine zero_lt_one.trans_le (le_liminf_of_le hu.isCoboundedUnder_flip ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have H : G (coordOrder 0) n=univ := by
    ext v; simp only [G,mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨⟨0,hn⟩,fun j k=>Fin.elim0 k⟩
  simp [a,H,Measure.real]
/-- Positive lower limiting leader probability for every finite product (including the empty product). -/
theorem coord_criterion {d : ℕ} (ν : Fin d→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] :
    (0<liminf (a (coordOrder d) (coordLaw ν)) atTop) ↔
    ∀ i j, i≠j→TopAtom (ν i) ∨ TopAtom (ν j) := by
  constructor
  · exact coord_positive_pair ν
  · intro h
    cases d with
    | zero => exact coord_zero ν
    | succ d =>
      by_cases he : ∃ i, ¬TopAtom (ν i)
      · obtain ⟨i,hi⟩ := he
        exact coord_positive_of_exception ν i fun j hj=>(h j i hj).resolve_right hi
      · push_neg at he
        exact coord_positive_of_exception ν 0 fun j _=>he j
end
end ZR
end

section
-- Previously TopExamples.lean; section keeps its local opens independent.
open MeasureTheory Filter Set Topology Finset
open scoped ENNReal
namespace ZR
noncomputable section
variable {X : Type*} [MeasurableSpace X] (O : MOrder X) (μ : Measure X) [IsProbabilityMeasure μ]
lemma top_hit_lower (n : ℕ) (t : X) (ht : ∀ᵐ y ∂μ,O.rel y t) :
    1-(1-μ.real {t})^n≤a O μ n := by
  let E : Set (Fin n→X) := {v | ∃ i,v i=t}
  have he : MeasurableSet E := by
    rw [show E=⋃ i : Fin n,(fun v : Fin n→X=>v i) ⁻¹' {t} by ext; simp [E]]
    exact MeasurableSet.iUnion fun i=>measurable_pi_apply i (singleton_meas O t)
  have H : ∀ᵐ v ∂iid μ n,∀ i,O.rel (v i) t := ae_all_iff.mpr fun i=>
    (measurePreserving_eval (fun _ : Fin n=>μ) i).quasiMeasurePreserving.ae ht
  have incl : ∀ᵐ v ∂iid μ n,v∈E→v∈G O n := by
    filter_upwards [H] with v hv hE
    obtain ⟨i,hi⟩ := hE
    exact Set.mem_iUnion.mpr ⟨i,fun j=>hi.symm ▸ hv j⟩
  have B : (iid μ n).real E≤a O μ n := by
    unfold a Measure.real
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae incl)
  have Ec : Eᶜ = {v | ∀ i,v i∈({t} : Set X)ᶜ} := by ext v; simp [E]
  have heq : (iid μ n).real E = 1-(1-μ.real {t})^n := by
    have H := probReal_compl_eq_one_sub (μ:=iid μ n) he
    rw [Ec,iid_all μ n,probReal_compl_eq_one_sub (singleton_meas O t)] at H
    linarith
  exact heq ▸ B
lemma top_leader_limit (t : X) (ht : ∀ᵐ y ∂μ,O.rel y t) (hp : 0<μ.real {t}) :
    Tendsto (a O μ) atTop (𝓝 1) := by
  have h0 := (prob_bounds μ {t}).2
  have H : Tendsto (fun n : ℕ=>1-(1-μ.real {t})^n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h0) (by linarith))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le H tendsto_const_nhds (fun n=>top_hit_lower O μ n t ht) (fun n=>(a_bounds O μ n).2)
lemma finite_support_atom {d : ℕ} (ν : Measure (Fin d→ℝ)) [IsProbabilityMeasure ν]
    (hs : ν.support.Finite) {t : Fin d→ℝ} (ht : t∈ν.support) : 0<ν.real {t} := by
  let V := (ν.support \ {t})ᶜ
  have hv : V ∈ 𝓝 t := ((hs.diff).isClosed.isOpen_compl).mem_nhds (by simp [V])
  have hpos := (Measure.mem_support_iff_forall t).mp ht V hv
  have he : V ∩ ν.support={t} := by
    ext x
    change (¬(x∈ν.support ∧ x≠t) ∧ x∈ν.support) ↔ x=t
    constructor
    · rintro ⟨H,hx⟩
      by_contra e
      exact H ⟨hx,e⟩
    · intro e; subst x
      exact ⟨fun h=>h.2 rfl,ht⟩
  have H := measure_inter_conull (μ:=ν) (s:=V) (Measure.measure_compl_support (μ:=ν))
  rw [he] at H
  rw [← H] at hpos
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
/-- Literal finite-support Conjecture 1, with no restriction on the independent scalar law. -/
theorem finite_block (d : ℕ) (ν : Measure (Fin d→ℝ)) (P : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (hs : ν.support.Finite) (t : Fin d→ℝ) (ht : t∈ν.support) (hmax : ∀ x∈ν.support,x≤t) :
    0<liminf (a (prodOrder realOrder (coordOrder d)) (P.prod ν)) atTop := by
  have hp := finite_support_atom ν hs ht
  have hmem : ∀ᵐ y ∂ν, y∈ν.support := Measure.support_mem_ae
  have he : ∀ᵐ y ∂ν,(coordOrder d).rel y t := hmem.mono fun y hy=>hmax y hy
  have hu : (atTop : Filter ℕ).IsBoundedUnder (·≤·) (a (prodOrder realOrder (coordOrder d)) (P.prod ν)) := isBoundedUnder_of ⟨1,fun n=>(a_bounds _ _ n).2⟩
  refine hp.trans_le (le_liminf_of_le hu.isCoboundedUnder_flip ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have H := block_lower realOrder (coordOrder d) P ν n t he
  rwa [real_great P hn,one_mul] at H
/-- An explicit infinite bounded discrete law with a top atom at 1. -/
def atom (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def infiniteLaw : Measure ℝ := Measure.sum fun n:ℕ=>(1/2:ℝ≥0∞)^(n+1) • Measure.dirac (atom n)
instance : IsProbabilityMeasure infiniteLaw := ⟨by
  unfold infiniteLaw
  simp only [Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,Set.indicator_of_mem,Set.mem_univ,Pi.one_apply,smul_eq_mul,mul_one]
  rw [ENNReal.tsum_geometric_add_one,ENNReal.sub_half ENNReal.one_ne_top]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
lemma atom_inj : Function.Injective atom := by
  intro i j h
  have H : (i:ℝ)+1=(j:ℝ)+1 := inv_injective (by simpa [atom,one_div] using h)
  exact_mod_cast (show (i:ℝ)=(j:ℝ) by linarith)
lemma atom_le (n : ℕ) : atom n≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
lemma atom_mass (n : ℕ) : 0 < infiniteLaw {atom n} := by
  have H := Measure.le_sum (fun n:ℕ=>(1/2:ℝ≥0∞)^(n+1) • Measure.dirac (atom n)) n {atom n}
  exact lt_of_lt_of_le (by simpa [Measure.smul_apply,smul_eq_mul] using (ENNReal.pow_pos (by norm_num : (0:ℝ≥0∞)<1/2) (n+1))) H
lemma infinite_support : infiniteLaw.support.Infinite := by
  apply (Set.infinite_range_of_injective atom_inj).mono
  rintro _ ⟨n,rfl⟩
  exact (Measure.mem_support_iff_forall _).mpr fun U hU =>
    (atom_mass n).trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
lemma infinite_top : TopAtom infiniteLaw := by
  refine ⟨1,?_ ,?_⟩
  · rw [ae_iff]
    simp only [not_le]
    change infiniteLaw (Ioi 1)=0
    unfold infiniteLaw
    rw [Measure.sum_apply _ measurableSet_Ioi]
    simp [Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ioi,not_lt_of_ge (atom_le _)]
  · exact ENNReal.toReal_pos (by simpa [atom] using (atom_mass 0).ne') (measure_ne_top _ _)
/-- Both marginals have infinite supports, yet their product has a leader with probability tending to one. -/
theorem infinite_counterexample : Tendsto (a pairOrder (infiniteLaw.prod infiniteLaw)) atTop (𝓝 1) := by
  obtain ⟨x,hx,hp⟩ := infinite_top
  have hxy : ∀ᵐ z ∂infiniteLaw.prod infiniteLaw, pairOrder.rel z (x,x) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hx,measurePreserving_snd.quasiMeasurePreserving.ae hx] with z h1 h2
    exact ⟨h1,h2⟩
  have hmass : 0<(infiniteLaw.prod infiniteLaw).real {(x,x)} := by
    rw [←Set.singleton_prod_singleton,measureReal_prod_prod]
    exact mul_pos hp hp
  exact top_leader_limit pairOrder (infiniteLaw.prod infiniteLaw) (x,x) hxy hmass
lemma swap_leader {Y : Type*} [MeasurableSpace Y] (P : MOrder Y) (ν : Measure Y) [IsProbabilityMeasure ν] (n : ℕ) :
    a (prodOrder O P) (μ.prod ν) n = a (prodOrder P O) (ν.prod μ) n := by
  have H := iid_map (μ.prod ν) (ν.prod μ) (show MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) from ⟨measurable_swap,Measure.prod_swap⟩) n
  have E : G (prodOrder O P) n = (fun v i=>Prod.swap (v i)) ⁻¹' G (prodOrder P O) n := by
    ext v; simp only [G,mem_iUnion,Set.mem_preimage]
    apply exists_congr
    intro i
    change (∀ j,O.rel (v j).1 (v i).1 ∧ P.rel (v j).2 (v i).2) ↔ ∀ j,P.rel (v j).2 (v i).2 ∧ O.rel (v j).1 (v i).1
    exact forall_congr' fun j=>and_comm
  unfold a
  rw [E,mp_real H (G_meas _ n)]
theorem finite_block_literal (d : ℕ) (ν : Measure (Fin d→ℝ)) (P : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (hs : ν.support.Finite) (t : Fin d→ℝ) (ht : t∈ν.support) (hmax : ∀ x∈ν.support,x≤t) :
    0<liminf (a (prodOrder (coordOrder d) realOrder) (ν.prod P)) atTop := by
  have E : a (prodOrder (coordOrder d) realOrder) (ν.prod P)=a (prodOrder realOrder (coordOrder d)) (P.prod ν) :=
    funext (swap_leader (coordOrder d) ν realOrder P)
  rw [E]
  exact finite_block d ν P hs t ht hmax
lemma noTop_unbounded (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ¬BddAbove ν.support) : ¬TopAtom ν := by
  rintro ⟨t,ht,_⟩
  obtain ⟨x,hx,hxt⟩ := not_bddAbove_iff.mp h t
  have hp := (Measure.mem_support_iff_forall x).mp hx (Ioi t) (Ioi_mem_nhds hxt)
  have he : ν (Ioi t)=0 := by
    rw [ae_iff] at ht
    simpa [Set.Ioi,not_le] using ht
  exact hp.ne' he
theorem unbounded_pair (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ¬BddAbove μ.support) (hn : ¬BddAbove ν.support) : liminf (a pairOrder (μ.prod ν)) atTop=0 := by
  have H := pair_noTop μ ν (noTop_unbounded μ hm) (noTop_unbounded ν hn)
  have hu : (atTop : Filter ℕ).IsBoundedUnder (·≤·) (a pairOrder (μ.prod ν)) := isBoundedUnder_of ⟨1,fun n=>(a_bounds _ _ n).2⟩
  exact le_antisymm H (le_liminf_of_le hu.isCoboundedUnder_flip (Filter.Eventually.of_forall fun n=>(a_bounds _ _ n).1))
end
end ZR
end
