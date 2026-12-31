import Recover
import CylinderHelp
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Prod
namespace Burton
open MeasureTheory Set
open scoped BigOperators

abbrev State := Fin 9→Bit
abbrev Input := Observed

def inputColor (x:Input) : Color := readMarkers x
def inputSeed (x:Input) : Seed := readSeeds x
def inputPrim (x:Input) : Port→Bit := readMasks x

theorem measurable_input_bit (z:Site) (b:Fin 9) : Measurable (fun x:Input=>x z b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply z)

theorem measurable_input_prim (p:Port) : Measurable (fun x:Input=>inputPrim x p) :=
  measurable_input_bit p.1 _

theorem measurable_input_seed (z:Site) : Measurable (fun x:Input=>inputSeed x z) :=
  measurable_input_bit z 1

theorem measurable_bit_add {Ω:Type*} [MeasurableSpace Ω] {f g:Ω→Bit}
    (hf:Measurable f) (hg:Measurable g) : Measurable (fun x=>f x+g x) :=
  (measurable_of_finite (fun p:Bit×Bit=>p.1+p.2)).comp (hf.prodMk hg)

theorem measurable_bit_mul {Ω:Type*} [MeasurableSpace Ω] {f g:Ω→Bit}
    (hf:Measurable f) (hg:Measurable g) : Measurable (fun x=>f x*g x) :=
  (measurable_of_finite (fun p:Bit×Bit=>p.1*p.2)).comp (hf.prodMk hg)

theorem measurable_bit_sub {Ω:Type*} [MeasurableSpace Ω] {f g:Ω→Bit}
    (hf:Measurable f) (hg:Measurable g) : Measurable (fun x=>f x-g x) :=
  (measurable_of_finite (fun p:Bit×Bit=>p.1-p.2)).comp (hf.prodMk hg)

theorem measurable_bit_sum {Ω ι:Type*} [MeasurableSpace Ω] (F:Finset ι) (f:ι→Ω→Bit)
    (h:∀i∈F,Measurable (f i)) : Measurable (fun x=>∑ i∈F, f i x) := by
  classical
  induction F using Finset.induction_on with
  | empty=>simp
  | insert i F hi ih=>
    simp only [Finset.sum_insert hi]
    apply measurable_bit_add (h i (Finset.mem_insert_self _ _))
    exact ih fun j hj=>h j (Finset.mem_insert_of_mem hj)


theorem measurable_cluster (C:Finset Site) :
    MeasurableSet {x:Input|Cluster (inputColor x) C} := by
  classical
  let f:Input→Bool:=fun x=>decide (Cluster (inputColor x) C)
  have hm:Measurable f:=CylinderHelp.local_meas (nearFin C) f (by
    intro x y h
    have hh:∀z∈Near (C:Set Site),inputColor x z=inputColor y z:=by
      intro z hz
      simp [inputColor,readMarkers,h z ((mem_nearFin _ _).2 hz)]
    have he:Cluster (inputColor x) C↔Cluster (inputColor y) C:=
      ⟨fun hC=>cluster_local hC hh,fun hC=>cluster_local hC (fun z hz=>(hh z hz).symm)⟩
    simp [f,he])
  have hh:=hm (measurableSet_singleton true)
  simpa [f,Set.preimage] using hh

theorem measurable_constTerm (C:Finset Site) :
    Measurable (fun x:Input=>constTerm (inputColor x) (inputSeed x) C) := by
  apply CylinderHelp.local_meas (C∪interiorFin C)
  intro x y h
  have hc:∀z∈C,inputSeed x z=inputSeed y z:=by
    intro z hz
    exact congrFun (h z (Finset.mem_union_left _ hz)) 1
  unfold constTerm
  apply Finset.sum_congr rfl
  intro z hz
  have he:=h z (Finset.mem_union_right _ hz)
  rw [coefficient_local hc,coefficient_local hc]
  simp [inputColor,inputSeed,readMarkers,readSeeds,he]

theorem measurable_maskCoeff (C:Finset Site) (p:Port) :
    Measurable (fun x:Input=>maskCoeff (inputSeed x) C p) := by
  apply CylinderHelp.local_meas C
  intro x y h
  exact coefficient_local (fun z hz=>congrFun (h z hz) 1) _ _

/-- A deterministic rule for choosing a pivot in every nonempty
candidate cluster; its value depends on C alone, not on its labels. -/
structure Rule where
  pivot : Finset Site→Port
  valid : ∀C:Finset Site,C.Nonempty→pivot C∈portBlock C

noncomputable def canonicalRule : Rule where
  pivot C:=(anchor C,0)
  valid C h:=(mem_portBlock C _).2 (Or.inl ⟨anchor_mem h,rfl⟩)

noncomputable def hiddenRule (a:Bool) (m:ℤ) : Rule := by
  classical
  exact {
    pivot:=fun C=>if h:Near (C:Set Site)⊆visible a m then (anchor C,0) else (omittedPort C a m h).val
    valid:=by
      intro C hc
      split_ifs with h
      · exact (mem_portBlock C _).2 (Or.inl ⟨anchor_mem hc,rfl⟩)
      · exact (omittedPort C a m h).property.1 }

noncomputable def rulePivot (η:Color) (ξ:Seed) (R:Rule) : Pivot (actualSystem η ξ) :=
  fun C=>⟨R.pivot C.val,R.valid C.val C.property.1⟩

theorem rulePivot_canonical (η:Color) (ξ:Seed) :
    rulePivot η ξ canonicalRule=actualPivot η ξ := rfl
theorem rulePivot_hidden (η:Color) (ξ:Seed) (a:Bool) (m:ℤ) :
    rulePivot η ξ (hiddenRule a m)=hiddenPivot η ξ a m := by
  classical
  funext C
  apply Subtype.ext
  change (if h:Near (C.val:Set Site)⊆visible a m then (anchor C.val,0)
      else (omittedPort C.val a m h).val)=(hiddenPivot η ξ a m C).val
  unfold hiddenPivot
  split_ifs <;> rfl

noncomputable def ruleMask (R:Rule) (x:Input) (p:Port) : Bit :=
  mask (actualSystem (inputColor x) (inputSeed x)) (rulePivot _ _ R) (inputPrim x) p

def StageCase (R:Rule) (n:ℕ) (p:Port) (C:Finset Site) (x:Input) : Prop :=
  Cluster (inputColor x) C ∧ R.pivot C=p ∧ rank C≤n

theorem stageCase_meas (R:Rule) (n:ℕ) (p:Port) (C:Finset Site) :
    MeasurableSet {x|StageCase R n p C x} := by
  classical
  by_cases h:R.pivot C=p∧rank C≤n
  · simpa [StageCase,h.1,h.2] using measurable_cluster C
  · have he:{x|StageCase R n p C x}=∅:=by ext x; simp [StageCase,h]
    rw [he]; exact MeasurableSet.empty

noncomputable def stageRhs (C:Finset Site) (p:Port) (prev:Input→Port→Bit) (x:Input) : Bit :=
  constTerm (inputColor x) (inputSeed x) C+
    (∑q∈sourcePorts C,maskCoeff (inputSeed x) C q*prev x q)-
      ∑q∈(portBlock C).erase p,inputPrim x q

theorem stageRhs_meas (C:Finset Site) (p:Port) (prev:Input→Port→Bit)
    (h:∀q,Measurable (fun x=>prev x q)) : Measurable (stageRhs C p prev) := by
  apply measurable_bit_sub
  · apply measurable_bit_add (measurable_constTerm C)
    apply measurable_bit_sum
    intro q _
    exact measurable_bit_mul (measurable_maskCoeff C q) (h q)
  · apply measurable_bit_sum
    intro q _
    exact measurable_input_prim q

/-- Rank truncations use only countable unions of finite cluster
certificates. Nonpivot values are primitive. -/
noncomputable def stage (R:Rule) (n:ℕ) : Input→Port→Bit :=
  match n with
  | 0=>inputPrim
  | k+1=>fun x p=>by
    classical
    exact if ∃C:Finset Site,StageCase R (k+1) p C x ∧ stageRhs C p (stage R k) x=1 then 1
      else if ∃C:Finset Site,StageCase R (k+1) p C x then 0 else inputPrim x p

theorem stage_meas (R:Rule) (n:ℕ) (p:Port) : Measurable (fun x=>stage R n x p) := by
  induction n generalizing p with
  | zero=>exact measurable_input_prim p
  | succ k ih=>
    classical
    let A:Set Input:={x|∃C:Finset Site,StageCase R (k+1) p C x ∧ stageRhs C p (stage R k) x=1}
    let B:Set Input:={x|∃C:Finset Site,StageCase R (k+1) p C x}
    have hA:MeasurableSet A:=CylinderHelp.union_meas _ (fun C=>
      (stageCase_meas R _ p C).inter ((stageRhs_meas C p (stage R k) ih) (measurableSet_singleton 1)))
    have hB:MeasurableSet B:=CylinderHelp.union_meas _ (stageCase_meas R _ p)
    have he : (fun x=>stage R (k+1) x p)=A.piecewise (fun _=>1)
        (B.piecewise (fun _=>0) (fun x=>inputPrim x p)) := by
      funext x
      simp [stage,A,B,Set.piecewise]
    rw [he]
    exact measurable_const.piecewise hA (measurable_const.piecewise hB (measurable_input_prim p))

theorem stageCase_unique {R:Rule} {n:ℕ} {p:Port} {x:Input} {C D:Finset Site}
    (hc:StageCase R n p C x) (hd:StageCase R n p D x) : C=D := by
  let c:OpenCluster (inputColor x):=⟨C,hc.1⟩
  let d:OpenCluster (inputColor x):=⟨D,hd.1⟩
  have he:c=d:=block_unique c d
    (hc.2.1 ▸ R.valid C hc.1.1) (hd.2.1 ▸ R.valid D hd.1.1)
  exact congrArg Subtype.val he

theorem stage_at_case {R:Rule} {k:ℕ} {p:Port} {C:Finset Site} {x:Input}
    (hc:StageCase R (k+1) p C x) :
    stage R (k+1) x p=stageRhs C p (stage R k) x := by
  classical
  change (if ∃D:Finset Site,StageCase R (k+1) p D x ∧ stageRhs D p (stage R k) x=1 then 1
    else if ∃D:Finset Site,StageCase R (k+1) p D x then 0 else inputPrim x p)=_
  split_ifs with h h'
  · obtain ⟨D,hd,he⟩:=h
    rw [stageCase_unique hd hc] at he
    exact he.symm
  · rcases bit_zero_or_one (stageRhs C p (stage R k) x) with he|he
    · exact he.symm
    · exact (h ⟨C,hc,he⟩).elim
  · exact (h' ⟨C,hc⟩).elim

theorem stage_no_case {R:Rule} {k:ℕ} {p:Port} {x:Input}
    (hc:¬∃C:Finset Site,StageCase R (k+1) p C x) :
    stage R (k+1) x p=inputPrim x p := by
  classical
  change (if ∃D:Finset Site,StageCase R (k+1) p D x ∧ stageRhs D p (stage R k) x=1 then 1
    else if ∃D:Finset Site,StageCase R (k+1) p D x then 0 else inputPrim x p)=_
  have hn:¬∃D:Finset Site,StageCase R (k+1) p D x ∧ stageRhs D p (stage R k) x=1:=by
    rintro ⟨D,hD,_⟩; exact hc ⟨D,hD⟩
  rw [if_neg hn,if_neg hc]

theorem stage_correct (R:Rule) (x:Input) (n:ℕ) (p:Port)
    (h:portRank (actualSystem (inputColor x) (inputSeed x)) p≤n) :
    stage R n x p=ruleMask R x p := by
  classical
  let S:=actualSystem (inputColor x) (inputSeed x)
  let v:=rulePivot (inputColor x) (inputSeed x) R
  induction n generalizing p with
  | zero=>
    cases he:S.owner p with
    | none=>exact (mask_free S v _ he).symm
    | some C=>
      have hh:=rank_of_owner S he
      have hp:=S.rank_pos C
      change portRank S p≤0 at h
      omega
  | succ k ih=>
    cases he:S.owner p with
    | none=>
      rw [stage_no_case,show ruleMask R x p=inputPrim x p from mask_free S v _ he]
      intro hh
      obtain ⟨C,hC⟩:=hh
      have hC':S.owner p=some (⟨C,hC.1⟩:OpenCluster (inputColor x)):=
        (owner_iff _ _ _).2 (hC.2.1 ▸ R.valid C hC.1.1)
      rw [he] at hC'
      contradiction
    | some C=>
      by_cases hp:p=(v C).val
      · have hk:rank C.val≤k+1:=by
          change portRank S p≤k+1 at h
          rw [rank_of_owner S he] at h
          exact h
        have hc:StageCase R (k+1) p C.val x:=⟨C.property,hp.symm,hk⟩
        rw [stage_at_case hc]
        unfold ruleMask
        rw [hp,mask_pivot]
        change stageRhs C.val (v C).val (stage R k) x =
          constTerm (inputColor x) (inputSeed x) C.val+
          (∑q∈sourcePorts C.val,maskCoeff (inputSeed x) C.val q*ruleMask R x q)-
          ∑q∈(portBlock C.val).erase (v C).val,inputPrim x q
        unfold stageRhs
        congr 1
        apply congrArg (constTerm (inputColor x) (inputSeed x) C.val + ·)
        apply Finset.sum_congr rfl
        intro q hq
        have hlt:=S.lower C q hq
        rw [ih q (by change portRank S q≤k; change portRank S q<rank C.val at hlt; omega)]
      · rw [stage_no_case,show ruleMask R x p=inputPrim x p from mask_nonpivot S v _ he hp]
        intro hh
        obtain ⟨D,hD⟩:=hh
        have hd:S.owner p=some (⟨D,hD.1⟩:OpenCluster (inputColor x)):=
          (owner_iff _ _ _).2 (hD.2.1 ▸ R.valid D hD.1.1)
        have hCD:C=(⟨D,hD.1⟩:OpenCluster (inputColor x)):=Option.some.inj (he.symm.trans hd)
        exact hp (by rw [hCD]; exact hD.2.1.symm)

theorem ruleMask_meas (R:Rule) (p:Port) : Measurable (fun x=>ruleMask R x p) := by
  classical
  let A:Set Input:={x|∀N:ℕ,∃n:ℕ,N≤n ∧ stage R n x p=1}
  have hA : MeasurableSet A := by
    have he:A=⋂N:ℕ,⋃n:ℕ,{x|N≤n ∧ stage R n x p=1}:=by ext x; simp [A]
    rw [he]
    apply MeasurableSet.iInter
    intro N
    apply MeasurableSet.iUnion
    intro n
    by_cases h:N≤n
    · have hp := (stage_meas R n p) (measurableSet_singleton (1:Bit))
      convert hp using 1
      ext x
      simp [h]
    · simp [h]
  have he : (fun x=>ruleMask R x p)=A.piecewise (fun _=>1) (fun _=>0) := by
    funext x
    have hstable (n:ℕ) (h:portRank (actualSystem (inputColor x) (inputSeed x)) p≤n):=
      stage_correct R x n p h
    by_cases h:ruleMask R x p=1
    · have hA':x∈A:=by
        intro N
        let n:=max N (portRank (actualSystem (inputColor x) (inputSeed x)) p)
        exact ⟨n,le_max_left _ _,(hstable n (le_max_right _ _)).trans h⟩
      simp [hA',h,Set.piecewise]
    · have hA':x∉A:=by
        intro hx
        obtain ⟨n,hn,he⟩:=hx (portRank (actualSystem (inputColor x) (inputSeed x)) p)
        exact h ((hstable n hn).symm.trans he)
      have hz:ruleMask R x p=0:=(bit_zero_or_one _).resolve_right h
      simp [hA',hz,Set.piecewise]
  rw [he]
  exact measurable_const.piecewise hA measurable_const

theorem mask_input_meas (p:Port) : Measurable (fun x:Input=>masks (inputColor x) (inputSeed x) (inputPrim x) p) := by
  simpa only [ruleMask,rulePivot_canonical,masks] using ruleMask_meas canonicalRule p

theorem hidden_input_meas (a:Bool) (m:ℤ) (p:Port) :
    Measurable (fun x:Input=>sideMasks (inputColor x) (inputSeed x) (inputPrim x) a m p) := by
  simpa only [ruleMask,rulePivot_hidden,sideMasks] using ruleMask_meas (hiddenRule a m) p

theorem observed_input_meas : Measurable (fun x:Input=>observed (inputColor x) (inputSeed x) (inputPrim x)) := by
  apply measurable_pi_lambda
  intro z
  apply measurable_pi_lambda
  intro b
  refine Fin.addCases (m:=2) (n:=7) ?_ ?_ b
  · intro j
    fin_cases j
    · have h : (fun x:Input=>colorBit (inputColor x z))=fun x=>x z 0:=by
        funext x; rcases bit_zero_or_one (x z 0) with h|h <;> simp [inputColor,readMarkers,colorBit,h]
      change Measurable (fun x=>labelsToObserved (inputColor x) (inputSeed x) (masks (inputColor x) (inputSeed x) (inputPrim x)) z 0)
      simp only [obs_marker]
      rw [h]
      exact measurable_input_bit z 0
    · change Measurable (fun x=>labelsToObserved (inputColor x) (inputSeed x) (masks (inputColor x) (inputSeed x) (inputPrim x)) z 1)
      simp only [obs_seed]
      exact measurable_input_bit z 1
  · intro p
    simpa [observed,labelsToObserved] using mask_input_meas (z,p)

end Burton
