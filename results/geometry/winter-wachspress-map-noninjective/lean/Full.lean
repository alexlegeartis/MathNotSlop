import Pyramid3Law

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WinterW

section Generic
variable {E I:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable [Measure.IsAddHaarMeasure (volume:Measure E)] [Fintype I] [Nonempty I]

def evalPolar (a:I→E→ₗ[ℝ]ℝ):Set E:={u | ∀ i,a i u≤1}

/-- The actual dual pyramids cover the actual polar. -/
theorem cone_cover (a:I→E→ₗ[ℝ]ℝ)(good:GoodEval a)(hf:∀ i,(EvalFacet a i).Nonempty):
    evalPolar a=⋃ i:I,EvalCone a i:=by
  ext u
  constructor
  · intro hu
    obtain ⟨i,_,hmax⟩:=Finset.exists_max_image (Finset.univ:Finset I) (fun j=>a j u) Finset.univ_nonempty
    have H:∀ j,a j u≤a i u:=fun j=>hmax j (Finset.mem_univ _)
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [evalCone_eq_domCone good (hf i)]
    exact ⟨max_nonneg good H,hu i,H⟩
  · intro h
    obtain ⟨i,hi⟩:=mem_iUnion.mp h
    rw [evalCone_eq_domCone good (hf i)] at hi
    exact fun j=>(hi.2.2 j).trans hi.2.1

/-- Distinct vertex functionals have overlapping dual cones only on
a proper linear hyperplane, a null set for Lebesgue measure. -/
theorem cone_pairwise_ae (a:I→E→ₗ[ℝ]ℝ)(good:GoodEval a)(hf:∀ i,(EvalFacet a i).Nonempty)
    (hinj:Function.Injective a):
    Pairwise (fun i j=>AEDisjoint (volume:Measure E) (EvalCone a i) (EvalCone a j)):=by
  intro i j hij
  change (volume:Measure E) (EvalCone a i∩EvalCone a j)=0
  apply le_antisymm _ bot_le
  have H:EvalCone a i∩EvalCone a j⊆((a i-a j).ker:Set E):=by
    rintro u ⟨hu,hv⟩
    rw [evalCone_eq_domCone good (hf i)] at hu
    rw [evalCone_eq_domCone good (hf j)] at hv
    change (a i-a j) u=0
    rw [LinearMap.sub_apply,sub_eq_zero]
    exact le_antisymm (hv.2.2 i) (hu.2.2 j)
  calc
    _≤volume ((a i-a j).ker:Set E):=measure_mono H
    _=0:=Measure.addHaar_submodule _ _ (by
      intro hker
      have hzero:=LinearMap.ker_eq_top.mp hker
      exact hij (hinj (sub_eq_zero.mp hzero)))

theorem polar_volume_sum (a:I→E→ₗ[ℝ]ℝ)(good:GoodEval a)(hf:∀ i,(EvalFacet a i).Nonempty)
    (hcont:∀ i,Continuous (a i))(hinj:Function.Injective a):
    (volume:Measure E) (evalPolar a)=∑ i:I,(volume:Measure E) (EvalCone a i):=by
  rw [cone_cover a good hf,
    measure_iUnion₀ (cone_pairwise_ae a good hf hinj) (fun i=>(evalCone_measurable a hcont good i (hf i)).nullMeasurableSet),
    tsum_fintype]

/-- Exact source's 'proportion of total polar volume' is the same
as normalized sum of dual cone volumes. This checks even the
normalization interface. -/
theorem polar_volume_total (a:I→E→ₗ[ℝ]ℝ)(good:GoodEval a)(hf:∀ i,(EvalFacet a i).Nonempty)
    (hcont:∀ i,Continuous (a i))(hinj:Function.Injective a)(hpos:∀ i,0<ew a i):
    volE (evalPolar a)=etotal a:=by
  have hfinite:∀ i,(volume:Measure E) (EvalCone a i)≠∞:=by
    intro i hi
    have H:=hpos i
    unfold ew volE at H
    rw [hi,ENNReal.toReal_top] at H
    exact lt_irrefl _ H
  unfold volE etotal ew
  rw [polar_volume_sum a good hf hcont hinj,ENNReal.toReal_sum (fun i _=>hfinite i)]
  rfl

end Generic

theorem dotK_self_nonneg (k:ℕ)(v:Space k):0≤dotK k v v:=by
  induction k with
  | zero=>
    change 0≤dot3 v v
    unfold dot3
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  | succ k ih=>
    rw [dotK_succ]
    exact add_nonneg (ih v.1) (mul_self_nonneg _)

theorem dotK_self_zero (k:ℕ)(v:Space k)(h:dotK k v v=0):v=0:=by
  induction k with
  | zero=>
    rcases v with ⟨x,y,z⟩
    change x*x+y*y+z*z=0 at h
    have hx:x=0:=by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    have hy:y=0:=by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    have hz:z=0:=by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    simp [hx,hy,hz]
  | succ k ih=>
    rcases v with ⟨u,s⟩
    rw [dotK_succ] at h
    have h0:=dotK_self_nonneg k u
    have hu:dotK k u u=0:=by nlinarith [sq_nonneg s]
    have hs:s=0:=by nlinarith [sq_nonneg s]
    exact Prod.ext (ih u hu) hs

theorem dotK_injective (k:ℕ):Function.Injective (dotK k):=by
  intro u v h
  have H:dotK k (u-v) (u-v)=0:=by
    rw [map_sub,dotK_sym k (u-v) u,dotK_sym k (u-v) v,h,sub_self]
  exact sub_eq_zero.mp (dotK_self_zero k (u-v) H)

theorem evalK_inj (k:ℕ)(y:ℝ):Function.Injective (evalK k y):=by
  intro i j h
  rw [evalK_actual,evalK_actual] at h
  have H:=dotK_injective k h
  exact verticesP_injective k (sub_left_inj.mp H)

lemma base_weight_pos {y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1)(i:Lab):
    0<ew (baseEval y) i:=by
  change 0<vol3 (cone3 (axis y) i)
  let a:=stripLaw_proved
  let p:=pyramid3Law_proved
  let l:=linearLaw_proved
  fin_cases i
  · change 0<vol3 (cone3 (axis y) 0)
    rw [cone0_volume a p l hy hy1];exact div_pos (wa_pos hy) (by norm_num)
  · change 0<vol3 (cone3 (axis y) 1)
    rw [cone1_volume a p l hy hy1];exact div_pos (wb_pos hy) (by norm_num)
  · change 0<vol3 (cone3 (axis y) 2)
    rw [cone2_volume a p l hy hy1];exact div_pos (wa_pos hy) (by norm_num)
  · change 0<vol3 (cone3 (axis y) 3)
    rw [cone3_volume a p l hy hy1];exact div_pos (wb_pos hy) (by norm_num)
  · change 0<vol3 (cone3 (axis y) 4)
    rw [cone4_volume a p l hy hy1];exact div_pos (we_pos hy) (by norm_num)
  · change 0<vol3 (cone3 (axis y) 5)
    rw [cone5_volume a p l hy hy1];exact div_pos (wf_pos hy) (by norm_num)

lemma iter_weight_pos (k:ℕ){y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1)(i:Idx k):
    0<ew (evalK k y) i:=by
  induction k with
  | zero=>exact base_weight_pos hy hy1 i
  | succ k ih=>
    rcases i with ⟨i,j⟩
    change 0<ew (prodEval (evalK k y) 0) (i,j)
    have ht:(0:ℝ)∈Ioo (-1) 1:=by constructor <;> norm_num
    rw [weight_product _ (evalK_cont k y) (evalK_good k hy) (allPyramid_proved k) ht i j (evalK_facets k hy i)]
    have H:=ih i
    have HJ:=abs_pos.mpr (bj_ne_zero ht j)
    positivity

/-- The actual polar at each selected interior point, not just the
vertex inequality set, has volume equal to the cone normalization. -/
theorem exact_polar_normalization (k:ℕ){y:ℝ}(hy:y∈Ioo (-hi) hi)(hy1:y∈Icc (-1) 1):
    volE {u:Space k | ∀ v∈PK k,dotK k (v-xK k y) u≤1}=etotal (evalK k y):=by
  have he:{u:Space k | ∀ v∈PK k,dotK k (v-xK k y) u≤1}=evalPolar (evalK k y):=by
    ext u
    change (∀ v∈PK k,dotK k (v-xK k y) u≤1)↔∀ i,evalK k y i u≤1
    simp_rw [evalK_actual]
    exact (actual_polarK k (xK k y) u).symm
  rw [he]
  exact polar_volume_total (evalK k y) (evalK_good k hy) (evalK_facets k hy) (evalK_cont k y)
    (evalK_inj k y) (iter_weight_pos k hy hy1)

/-- Exact six entries of the published rational cone-volume table. -/
theorem exact_cone_table :
    vol3 (cone3 (axis (-1/2)) 0)=105060200/177916203 ∧
    vol3 (cone3 (axis (-1/2)) 2)=105060200/177916203 ∧
    vol3 (cone3 (axis (-1/2)) 1)=11372600/6589489 ∧
    vol3 (cone3 (axis (-1/2)) 3)=11372600/6589489 ∧
    vol3 (cone3 (axis (-1/2)) 4)=13400/3442951 ∧
    vol3 (cone3 (axis (-1/2)) 5)=13400/132651:=by
  have hy:(-1/2:ℝ)∈Ioo (-hi) hi:=by constructor <;> norm_num [hi,eta]
  have hy1:(-1/2:ℝ)∈Icc (-1) 1:=by constructor <;> norm_num
  rw [cone0_volume stripLaw_proved pyramid3Law_proved linearLaw_proved hy hy1,
    cone2_volume stripLaw_proved pyramid3Law_proved linearLaw_proved hy hy1,
    cone1_volume stripLaw_proved pyramid3Law_proved linearLaw_proved hy hy1,
    cone3_volume stripLaw_proved pyramid3Law_proved linearLaw_proved hy hy1,
    cone4_volume stripLaw_proved pyramid3Law_proved linearLaw_proved hy hy1,
    cone5_volume stripLaw_proved pyramid3Law_proved linearLaw_proved hy hy1]
  norm_num [wa,wb,we,wf,L,M,hi,eta]

/-- Full unconditional original theorem and all stated-dimensional
extension, with all four geometric volume formulas now proved in Lean. -/
theorem winter_unconditional (k:ℕ):
    Module.finrank ℝ (Space k)=3+k ∧
    (PK k).extremePoints ℝ=range (pK k) ∧ (QK k).extremePoints ℝ=range (qK k) ∧
    (∀ F:Set (Idx k),MaxLabels (scoreK k (pK k)) F↔MaxLabels (scoreK k (qK k)) F)∧
    ∃ a b c:Space k,
      a∈interior (PK k)∧b∈interior (PK k)∧c∈interior (PK k)∧
      a≠b∧a≠c∧b≠c∧tK k (1/16)∈interior (QK k)∧
      wachAt k a=tK k (1/16)∧wachAt k b=tK k (1/16)∧wachAt k c=tK k (1/16):=by
  obtain ⟨hd,_,_,hfaces,_,htriple⟩:=all_dimensions_actual stripLaw_proved pyramid3Law_proved linearLaw_proved allPyramid_proved k
  exact ⟨hd,verticesP_actual k,verticesQ_actual k,hfaces,htriple⟩

theorem noninjective_actual (k:ℕ):¬Set.InjOn (wachAt k) (interior (PK k)):=by
  intro hinj
  obtain ⟨_,_,_,_,a,b,c,ha,hb,hc,hab,hac,hbc,ht,hea,heb,hec⟩:=winter_unconditional k
  exact hab (hinj ha hb (hea.trans heb.symm))

#print axioms polar_volume_total
#print axioms exact_polar_normalization
#print axioms exact_cone_table
#print axioms winter_unconditional
#print axioms noninjective_actual
end WinterW
