import ProbabilityCore
namespace Burton
set_option warn.classDefReducibility false
open MeasureTheory Set

theorem candidate_measurable (F C:Finset Site) (z:Site) (b:Fin 9) :
    MeasurableSet {X:Observed|Candidate X F C z b} := by
  classical
  let f:Observed→Bool:=fun X=>decide (Candidate X F C z b)
  have hm:Measurable f:=CylinderHelp.local_meas (candidateSites F C) f (by
    intro X Y h
    simp [f,candidate_local h])
  simpa [f,Set.preimage] using hm (measurableSet_singleton true)

theorem decode_measurable (F:Finset Site) (z:Site) (b:Fin 9) :
    Measurable (fun X:Observed=>decode X F z b) := by
  classical
  let A:Set Observed:={X|∃C:Finset Site,Candidate X F C z b}
  have hA:MeasurableSet A:=CylinderHelp.union_meas _ (fun C=>candidate_measurable F C z b)
  have he:(fun X=>decode X F z b)=A.piecewise (fun _=>1) (fun _=>0):=by
    funext X; simp [decode,A,Set.piecewise]
  rw [he]
  exact measurable_const.piecewise hA measurable_const

def exteriorCut (F:Finset Site) (X:Observed) : {z:Site // z∉F}→State := fun z=>X z.val
def exteriorSigma (F:Finset Site) : MeasurableSpace Observed :=
  MeasurableSpace.comap (exteriorCut F) inferInstance
def tailSigma : MeasurableSpace Observed := ⨅F:Finset Site,exteriorSigma F

noncomputable def fillOutside (F:Finset Site) (u:{z:Site//z∉F}→State) : Observed := by
  classical
  exact fun z=>if hz:z∉F then u ⟨z,hz⟩ else fun _=>0

theorem fillOutside_measurable (F:Finset Site) : Measurable (fillOutside F) := by
  classical
  apply measurable_pi_lambda
  intro z
  unfold fillOutside
  by_cases hz:z∉F
  · simpa [hz] using (measurable_pi_apply (⟨z,hz⟩ : {z:Site//z∉F}) :
      Measurable (fun w:({z:Site//z∉F}→State)=>w ⟨z,hz⟩))
  · simpa [hz] using (measurable_const:Measurable (fun _ : ({z:Site//z∉F}→State)=> (fun _=> (0:Bit))))

theorem decode_exterior_meas (F:Finset Site) (z:Site) (b:Fin 9) :
    @Measurable Observed Bit (exteriorSigma F) _ (fun X=>decode X F z b) := by
  have he : (fun X=>decode X F z b) =
      (fun X=>decode X F z b) ∘ fillOutside F ∘ exteriorCut F := by
    funext X
    apply decode_exterior
    intro w hw
    simp [fillOutside,exteriorCut,hw]
  rw [he]
  exact ((decode_measurable F z b).comp (fillOutside_measurable F)).comp (comap_measurable _)

theorem exterior_mono {F G:Finset Site} (h:F⊆G) : exteriorSigma G≤exteriorSigma F := by
  have he:exteriorCut G=(fun X:({z:Site//z∉F}→State)=>fun z:{z:Site//z∉G}=>X ⟨z.val,fun hz=>z.property (h hz)⟩)∘exteriorCut F:=rfl
  have hm:Measurable (fun X:({z:Site//z∉F}→State)=>fun z:{z:Site//z∉G}=>X ⟨z.val,fun hz=>z.property (h hz)⟩):=
    measurable_pi_lambda _ fun _=>measurable_pi_apply _
  apply Measurable.comap_le
  change @Measurable Observed _ (exteriorSigma F) _ (exteriorCut G)
  rw [he]
  exact hm.comp (comap_measurable _)

noncomputable def exhaust (n:ℕ) : Finset Site :=
  (Finset.Icc (-(n:ℤ)) n).product (Finset.Icc (-(n:ℤ)) n)

theorem exhaust_contains (F:Finset Site) (n:ℕ) (h:bound F≤n) : F⊆exhaust n := by
  intro z hz
  have hz':=bound_coords hz
  apply Finset.mem_product.mpr
  rw [Finset.mem_Icc,Finset.mem_Icc]
  omega

/-- Use a limsup of the individual exterior decoders. This is
measurable in the RAW intersection, not merely in each completed
sigma-field separately. -/
noncomputable def tailRead (X:Observed) (z:Site) (b:Fin 9) : Bit := by
  classical
  exact if ∀N:ℕ,∃n:ℕ,N≤n ∧ decode X (exhaust n) z b=1 then 1 else 0

theorem tailRead_meas (z:Site) (b:Fin 9) :
    @Measurable Observed Bit tailSigma _ (fun X=>tailRead X z b) := by
  classical
  apply Measurable.of_comap_le
  unfold tailSigma
  apply le_iInf
  intro F
  apply Measurable.comap_le
  let A:Set Observed:={X|∀N:ℕ,∃n:ℕ,N≤n ∧ decode X (exhaust n) z b=1}
  have hrepr : A=⋂N:ℕ,⋃n:ℕ,{X| max N (bound F)≤n ∧ decode X (exhaust n) z b=1}:=by
    ext X
    change (∀N:ℕ,∃n:ℕ,N≤n ∧ decode X (exhaust n) z b=1) ↔ _
    simp only [Set.mem_iInter,Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro h N
      exact h (max N (bound F))
    · intro h N
      obtain ⟨n,hn,he⟩:=h N
      exact ⟨n,(le_max_left _ _).trans hn,he⟩
  have hm : @MeasurableSet Observed (exteriorSigma F) A := by
    rw [hrepr]
    apply MeasurableSet.iInter
    intro N
    apply MeasurableSet.iUnion
    intro n
    by_cases h:max N (bound F)≤n
    · have hF:F⊆exhaust n:=exhaust_contains F n ((le_max_right _ _).trans h)
      have hd:=decode_exterior_meas (exhaust n) z b
      have hh:@Measurable Observed Bit (exteriorSigma F) _ (fun X=>decode X (exhaust n) z b):=
        Measurable.of_comap_le (hd.comap_le.trans (exterior_mono hF))
      simpa [h,Set.preimage] using hh (measurableSet_singleton 1)
    · simp [h]
  have he:(fun X=>tailRead X z b)=A.piecewise (fun _=>1) (fun _=>0):=by
    funext X; simp [tailRead,A,Set.piecewise]
  rw [he]
  exact measurable_const.piecewise hm measurable_const

theorem tailRead_correct (X:Observed) (z:Site) (b:Fin 9)
    (h:∀n, z∈exhaust n→decode X (exhaust n) z b=X z b) :
    tailRead X z b=X z b := by
  classical
  have hmem (n:ℕ) (hn:bound ({z}:Finset Site)≤n) : z∈exhaust n:=
    exhaust_contains {z} n hn (Finset.mem_singleton_self _)
  rcases bit_zero_or_one (X z b) with hz|hz
  · have hh:¬(∀N:ℕ,∃n:ℕ,N≤n∧decode X (exhaust n) z b=1):=by
      intro hh
      obtain ⟨n,hn,he⟩:=hh (bound ({z}:Finset Site))
      have hf:decode X (exhaust n) z b=0:=(h n (hmem n hn)).trans hz
      rw [hf] at he
      exact zero_ne_one he
    simp [tailRead,hh,hz]
  · have hh:∀N:ℕ,∃n:ℕ,N≤n∧decode X (exhaust n) z b=1:=by
      intro N
      let n:=max N (bound ({z}:Finset Site))
      exact ⟨n,le_max_left _ _,(h n (hmem n (le_max_right _ _))).trans hz⟩
    simp [tailRead,hh,hz]

end Burton
