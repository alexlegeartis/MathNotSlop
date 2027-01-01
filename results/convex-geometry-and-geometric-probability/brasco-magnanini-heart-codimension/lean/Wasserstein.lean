import GeneralHeart
namespace BM
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def Coupling (μ ν:Measure V) (π:Measure (V×V)) : Prop :=
  Measure.map Prod.fst π=μ ∧ Measure.map Prod.snd π=ν

def costFn (z:V×V):ℝ:=dist z.1 z.2
def costSet (μ ν:Measure V):Set ℝ:=
  {r|∃π:Measure (V×V),Coupling μ ν π ∧ Integrable costFn π ∧ r=∫z,costFn z∂π}
def W1 (μ ν:Measure V):ℝ:=sInf (costSet μ ν)

theorem cost_bdd (μ ν:Measure V):BddBelow (costSet μ ν):=by
  refine ⟨0,?_⟩
  rintro r ⟨π,_,_,rfl⟩
  exact integral_nonneg (fun _=>dist_nonneg)

def graphLaw (μ:Measure V) (F:V→V):Measure (V×V):=
  Measure.map (fun x=>(x,F x)) μ

theorem graph_coupling (μ:Measure V) (F:V→V) (hf:Measurable F) :
    Coupling μ (Measure.map F μ) (graphLaw μ F):=by
  have hm:Measurable (fun x:V=>(x,F x)):=measurable_id.prodMk hf
  constructor
  · rw [graphLaw,Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [graphLaw,Measure.map_map measurable_snd hm]
    rfl

theorem graph_integrable {μ:Measure V} (F:V→V) (hf:Measurable F)
    (hi:Integrable (fun x=>dist x (F x)) μ):Integrable costFn (graphLaw μ F):=by
  apply (integrable_map_measure ((continuous_fst.dist continuous_snd : Continuous (costFn:V×V→ℝ)).aestronglyMeasurable)
    ((measurable_id.prodMk hf).aemeasurable)).mpr
  exact hi

theorem graph_cost (μ:Measure V) (F:V→V) (hf:Measurable F) :
    (∫z,costFn z∂graphLaw μ F)=∫x,dist x (F x)∂μ :=
  integral_map ((measurable_id.prodMk hf).aemeasurable)
    ((continuous_fst.dist continuous_snd : Continuous (costFn:V×V→ℝ)).aestronglyMeasurable)

/-- With compact carriers the integrable-cost requirement is automatic:
the finite first moments of the two marginals bound the distance. -/
theorem coupling_cost_integrable {μ ν:Measure V} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hc:CompactCarrier μ) (hd:CompactCarrier ν) {π:Measure (V×V)} (hπ:Coupling μ ν π) :
    Integrable costFn π := by
  have h₁:Integrable norm (Measure.map Prod.fst π):=by rw [hπ.1]; exact integrable_cont hc continuous_norm
  have h₂:Integrable norm (Measure.map Prod.snd π):=by rw [hπ.2]; exact integrable_cont hd continuous_norm
  have hfst:Integrable (fun z:V×V=>‖z.1‖) π:=h₁.comp_measurable measurable_fst
  have hsnd:Integrable (fun z:V×V=>‖z.2‖) π:=h₂.comp_measurable measurable_snd
  apply (hfst.add hsnd).mono' (continuous_fst.dist continuous_snd : Continuous (costFn:V×V→ℝ)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  change ‖dist z.1 z.2‖≤‖z.1‖+‖z.2‖
  rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg,dist_eq_norm]
  exact norm_sub_le _ _

theorem map_compactCarrier {μ:Measure V} (hc:CompactCarrier μ) (F:V→V) (hf:Continuous F) :
    CompactCarrier (Measure.map F μ) := by
  obtain ⟨K,hK,hae⟩:=hc
  refine ⟨F '' K,hK.image hf,?_⟩
  apply (ae_map_iff (μ:=μ) (p:=fun y=>y∈F '' K) hf.aemeasurable (hK.image hf).isClosed.measurableSet).mpr
  filter_upwards [hae] with x hx
  exact mem_image_of_mem _ hx

/-- Elementary direction of the Kantorovich--Rubinstein bound:
every 1-Lipschitz observable difference is bounded by the cost
of every coupling. This does not assume the duality theorem. -/
theorem p_le_W1 {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) (A:End V):
    p μ A≤W1 μ (Measure.map A μ) := by
  let ν:=Measure.map A μ
  have hcost:Integrable (fun x=>dist x (A x)) μ:=
    integrable_cont hc (continuous_id.dist A.continuous)
  have hcne:(costSet μ ν).Nonempty :=
    ⟨_,graphLaw μ A,graph_coupling μ A A.continuous.measurable,graph_integrable A A.continuous.measurable hcost,rfl⟩
  apply le_csInf hcne
  rintro r ⟨π,hπ,hπint,rfl⟩
  apply delta_upper
  intro f
  let h:V×V→ℝ:=fun z=>f.val z.2-f.val z.1
  have hμ:Integrable f.val μ:=integrable_cont hc f.property.continuous
  letI : IsFiniteMeasure ν:=inferInstance
  have hν:Integrable f.val ν:=integrable_cont (map_compactCarrier hc A A.continuous) f.property.continuous
  have hf₁:Integrable (fun z:V×V=>f.val z.1) π:=by
    have hh:Integrable f.val (Measure.map Prod.fst π):=by rw [hπ.1]; exact hμ
    exact hh.comp_measurable measurable_fst
  have hf₂:Integrable (fun z:V×V=>f.val z.2) π:=by
    have hh:Integrable f.val (Measure.map Prod.snd π):=by rw [hπ.2]; exact hν
    exact hh.comp_measurable measurable_snd
  have he₁:(∫x,f.val x∂μ)=∫z,f.val z.1∂π:=by
    rw [←hπ.1,integral_map measurable_fst.aemeasurable f.property.continuous.aestronglyMeasurable]
  have he₂:(∫x,f.val (A x)∂μ)=∫z,f.val z.2∂π:=by
    have hg : (∫x,f.val x∂ν)=∫x,f.val (A x)∂μ:=
      integral_map (μ:=μ) A.continuous.aemeasurable f.property.continuous.aestronglyMeasurable
    rw [←hg,←hπ.2,integral_map measurable_snd.aemeasurable f.property.continuous.aestronglyMeasurable]
  have hobs:observable μ A 1 f=∫z,h z∂π:=by
    have hi:Integrable (fun x=>f.val (A x)) μ:=integrable_cont hc (f.property.continuous.comp A.continuous)
    unfold observable h
    change (∫x,f.val (A x)-f.val x∂μ)=(∫z,f.val z.2-f.val z.1∂π)
    rw [integral_sub hi hμ,integral_sub hf₂ hf₁,he₂,he₁]
  rw [hobs,←Real.norm_eq_abs]
  calc
    ‖∫z,h z∂π‖≤∫z,‖h z‖∂π:=norm_integral_le_integral_norm _
    _≤∫z,costFn z∂π:=integral_mono (hf₂.sub hf₁).norm hπint (by
      intro z
      have hh:=f.property.dist_le_mul z.2 z.1
      rw [NNReal.coe_one,one_mul,dist_eq_norm] at hh
      simpa [h,costFn,dist_comm] using hh)

theorem symGroup_compact {μ:Measure V} [IsFiniteMeasure μ] (hc:CompactCarrier μ) :
    IsCompact (symGroup μ):=orth_compact.of_isClosed_subset (symGroup_closed hc) (fun _ ha=>ha.1)

/-- The Frobenius norm is expressed using any fixed orthonormal basis,
here the standard finite-dimensional basis of the ambient Hilbert space. -/
def frob (A:End V):ℝ := Real.sqrt (∑i:Fin (Module.finrank ℝ V),‖A (stdOrthonormalBasis ℝ V i)‖^2)
def frobDist (A:End V) (G:Set (End V)):ℝ :=
  sInf (Set.range fun g:G=>frob (A-g.val))

theorem frob_nonneg (A:End V):0≤frob A:=Real.sqrt_nonneg _

theorem frob_le_op (A:End V) : frob A≤(Module.finrank ℝ V+1:ℝ)*‖A‖ := by
  let n:=Module.finrank ℝ V
  have h₁(i:Fin n):‖A (stdOrthonormalBasis ℝ V i)‖≤‖A‖:=by
    have h:=(A.le_opNorm (stdOrthonormalBasis ℝ V i))
    rwa [(stdOrthonormalBasis ℝ V).orthonormal.norm_eq_one i,mul_one] at h
  have hsum: (∑i:Fin n,‖A (stdOrthonormalBasis ℝ V i)‖^2)≤(n:ℝ)*‖A‖^2:=by
    calc
      _≤ ∑_:Fin n,‖A‖^2:=Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (h₁ i) 2)
      _= _:=by simp
  unfold frob
  have hx:0≤(∑i:Fin n,‖A (stdOrthonormalBasis ℝ V i)‖^2):=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hsq:Real.sqrt (∑i:Fin n,‖A (stdOrthonormalBasis ℝ V i)‖^2)^2=
    (∑i:Fin n,‖A (stdOrthonormalBasis ℝ V i)‖^2):=Real.sq_sqrt hx
  change Real.sqrt (∑i:Fin n,‖A (stdOrthonormalBasis ℝ V i)‖^2)≤((n:ℝ)+1)*‖A‖
  have hn:0≤(n:ℝ):=by positivity
  have hbound: (n:ℝ)*‖A‖^2≤(((n:ℝ)+1)*‖A‖)^2:=by
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg ‖A‖),
      mul_nonneg hn (sq_nonneg ‖A‖),sq_nonneg ‖A‖]
  nlinarith [hsum,hbound,hsq,Real.sqrt_nonneg (∑i:Fin n,‖A (stdOrthonormalBasis ℝ V i)‖^2),
    mul_nonneg (by positivity:0≤(n:ℝ)+1) (norm_nonneg A)]

/-- Exactly the original general compact-support probability separation
lemma, in Frobenius distance and primal Wasserstein transport. -/
theorem wasserstein_symmetry_separation (μ:Measure V) [IsFiniteMeasure μ] (hc:CompactCarrier μ) :
    ∃c:ℝ,0<c ∧ ∀A∈(Orth:Set (End V)),
      c*frobDist A (symGroup μ)≤W1 μ (Measure.map A μ) := by
  obtain ⟨c,hcpos,hsep⟩:=symmetry_bound hc
  let k:ℝ:=Module.finrank ℝ V+1
  have hk:0<k:=by dsimp [k]; positivity
  refine ⟨c/k,div_pos hcpos hk,?_⟩
  intro A hA
  obtain ⟨g,hg,hnear⟩:=(symGroup_compact hc).exists_infDist_eq_dist ⟨1,symGroup_one μ⟩ A
  have hb:BddBelow (Set.range fun g:symGroup μ=>frob (A-g.val)):=⟨0,by rintro _ ⟨x,rfl⟩; exact frob_nonneg _⟩
  have hfd:frobDist A (symGroup μ)≤frob (A-g):=csInf_le hb (mem_range_self (⟨g,hg⟩:symGroup μ))
  have hh:frobDist A (symGroup μ)≤k*infDist A (symGroup μ):=by
    rw [hnear,dist_eq_norm]
    exact hfd.trans (frob_le_op (A-g))
  calc
    c/k*frobDist A (symGroup μ)≤c/k*(k*infDist A (symGroup μ)):=mul_le_mul_of_nonneg_left hh (div_nonneg hcpos.le hk.le)
    _=c*infDist A (symGroup μ):=by field_simp
    _≤p μ A:=hsep A hA
    _≤W1 μ (Measure.map A μ):=p_le_W1 hc A

end
end BM
