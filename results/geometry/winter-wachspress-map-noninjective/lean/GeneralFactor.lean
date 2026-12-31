import MainResults

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric
open scoped BigOperators ENNReal
namespace WinterW

abbrev RVec (n:ℕ):=Fin n→ℝ

def vecDot {n:ℕ}(u v:RVec n):ℝ:=∑ i:Fin n,u i*v i
def vecDotLin {n:ℕ}(u:RVec n):RVec n→ₗ[ℝ]ℝ where
  toFun := vecDot u
  map_add' v w:=by
    simp [vecDot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r v:=by
    simp [vecDot,Pi.smul_apply,smul_eq_mul,mul_comm r]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _;ring

lemma vecDot_sym {n:ℕ}(u v:RVec n):vecDot u v=vecDot v u:=by
  simp [vecDot,mul_comm]

lemma vecDot_single {n:ℕ}(u:RVec n)(j:Fin n):vecDot u (Pi.single j 1)=u j:=by
  simp [vecDot,Pi.single_apply,Finset.sum_ite_eq']

def vEval {n:ℕ}{I:Type*}(v:I→RVec n)(x:RVec n)(i:I):RVec n→ₗ[ℝ]ℝ:=vecDotLin (v i-x)

lemma vEval_apply {n:ℕ}{I:Type*}(v:I→RVec n)(x u:RVec n)(i:I):
    vEval v x i u=vecDot u (v i)-vecDot u x:=by
  change vecDot (v i-x) u=_
  rw [vecDot_sym (v i-x) u]
  change vecDotLin u (v i-x)=_
  rw [map_sub]
  rfl

section GenericVec
variable {n:ℕ}{I:Type*} [Fintype I] [Nonempty I]
variable (v:I→RVec n)(x:RVec n)

lemma vEval_cont (i:I):Continuous (vEval v x i):=LinearMap.continuous_of_finiteDimensional _

lemma interior_test (hx:x∈interior (convexHull ℝ (range v))):
    ∃ ε:ℝ,0<ε∧∀ j:Fin n,
      x+ε•(Pi.single j 1:RVec n)∈convexHull ℝ (range v)∧
      x-ε•(Pi.single j 1:RVec n)∈convexHull ℝ (range v):=by
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨r/2,by positivity,?_⟩
  intro j
  constructor
  · apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Pi.norm_single]
    simp [abs_of_pos hr]
    linarith
  · apply hball
    rw [Metric.mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Pi.norm_single]
    simp [abs_of_pos hr]
    linarith

lemma vEval_hull_upper (u:RVec n)(b:ℝ)(hb:∀ i,vEval v x i u≤b)
    {w:RVec n}(hw:w∈convexHull ℝ (range v)):vecDot (w-x) u≤b:=by
  have H:∀ i,vecDotLin u (v i)≤b+vecDot u x:=by
    intro i
    have H:=hb i
    rw [vEval_apply] at H
    change vecDot u (v i)≤_
    linarith
  have H:=hull_upper v (vecDotLin u) (b+vecDot u x) H hw
  change vecDot u w≤_ at H
  rw [vecDot_sym (w-x) u]
  change vecDotLin u (w-x)≤b
  rw [map_sub]
  change vecDot u w-vecDot u x≤b
  linarith

lemma vEval_good (hx:x∈interior (convexHull ℝ (range v))):GoodEval (vEval v x):=by
  intro u hu
  by_contra hn
  push_neg at hn
  obtain ⟨ε,hε,hball⟩:=interior_test v x hx
  have hzero:∀ j:Fin n,u j=0:=by
    intro j
    have H1:=vEval_hull_upper v x u 0 hn (hball j).1
    have H2:=vEval_hull_upper v x u 0 hn (hball j).2
    rw [add_sub_cancel_left,vecDot_sym] at H1
    rw [sub_sub_cancel_left,vecDot_sym] at H2
    change vecDotLin u (ε•(Pi.single j 1:RVec n))≤0 at H1
    change vecDotLin u (-(ε•(Pi.single j 1:RVec n)))≤0 at H2
    rw [map_smul,smul_eq_mul] at H1
    rw [map_neg,map_smul,smul_eq_mul] at H2
    change ε*vecDot u (Pi.single j 1)≤0 at H1
    change -(ε*vecDot u (Pi.single j 1))≤0 at H2
    rw [vecDot_single] at H1 H2
    have he:ε*u j=0:=by linarith
    exact (mul_eq_zero.mp he).resolve_left hε.ne'
  exact hu (funext hzero)

lemma vEval_injective (hv:Function.Injective v):Function.Injective (vEval v x):=by
  intro i j h
  apply hv
  funext k
  have H:=congrArg (fun l:RVec n→ₗ[ℝ]ℝ=>l (Pi.single k 1)) h
  simp only [vEval_apply,vecDot_sym (Pi.single k 1),vecDot_single] at H
  linarith

lemma vEval_facets (hx:x∈interior (convexHull ℝ (range v)))
    (hexposed:∀ i:I,∃ u:RVec n,u≠0∧∀ j:I,vecDot (v j) u≤vecDot (v i) u):
    ∀ i,(EvalFacet (vEval v x) i).Nonempty:=by
  intro i
  obtain ⟨u,hu,hmax⟩:=hexposed i
  apply evalFacet_from_max (vEval_good v x hx) hu
  intro j
  rw [vEval_apply,vEval_apply]
  have h:=hmax j
  rw [vecDot_sym (v j) u,vecDot_sym (v i) u] at h
  linarith

lemma vPolar_finite (hx:x∈interior (convexHull ℝ (range v))):
    (volume:Measure (RVec n)) (evalPolar (vEval v x))≠∞:=by
  obtain ⟨ε,hε,hball⟩:=interior_test v x hx
  have H:evalPolar (vEval v x)⊆Icc (fun _:Fin n=> -1/ε) (fun _:Fin n=>1/ε):=by
    intro u hu
    change ∀ i,vEval v x i u≤1 at hu
    constructor
    · intro j
      have H2:=vEval_hull_upper v x u 1 hu (hball j).2
      rw [sub_sub_cancel_left,vecDot_sym] at H2
      change vecDotLin u (-(ε•(Pi.single j 1:RVec n)))≤1 at H2
      rw [map_neg,map_smul,smul_eq_mul] at H2
      change -(ε*vecDot u (Pi.single j 1))≤1 at H2
      rw [vecDot_single] at H2
      have H:(-u j)≤1/ε:=(le_div_iff₀ hε).mpr (by nlinarith)
      change -1/ε≤u j
      simpa [neg_div] using neg_le_neg H
    · intro j
      have H1:=vEval_hull_upper v x u 1 hu (hball j).1
      rw [add_sub_cancel_left,vecDot_sym] at H1
      change vecDotLin u (ε•(Pi.single j 1:RVec n))≤1 at H1
      rw [map_smul,smul_eq_mul] at H1
      change ε*vecDot u (Pi.single j 1)≤1 at H1
      rw [vecDot_single] at H1
      exact (le_div_iff₀ hε).mpr (by nlinarith)
  have H1:(volume:Measure (RVec n)) (Icc (fun _:Fin n=> -1/ε) (fun _:Fin n=>1/ε))<∞:=by
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top (fun _ _=>ENNReal.ofReal_lt_top)
  exact ((measure_mono H).trans_lt H1).ne

lemma vPolar_pos:0<(volume:Measure (RVec n)) (evalPolar (vEval v x)):=by
  let O:Set (RVec n):=⋂ i:I,{u:RVec n | vEval v x i u<1}
  have ho:IsOpen O:=isOpen_iInter_of_finite (fun i=>isOpen_lt (vEval_cont v x i) continuous_const)
  have h0:(0:RVec n)∈O:=by simp [O]
  have hsub:O⊆evalPolar (vEval v x):=by
    intro u hu
    have H:∀ i,vEval v x i u<1:=by simpa [O] using hu
    exact fun i=>(H i).le
  letI : Measure.IsAddHaarMeasure (volume:Measure (RVec n)):=MeasureTheory.isAddHaarMeasure_volume_pi _
  exact Measure.measure_pos_of_nonempty_interior _ ⟨0,interior_maximal hsub ho h0⟩

lemma vEval_total_pos (hv:Function.Injective v)(hx:x∈interior (convexHull ℝ (range v)))
    (hexposed:∀ i:I,∃ u:RVec n,u≠0∧∀ j:I,vecDot (v j) u≤vecDot (v i) u):
    0<etotal (vEval v x):=by
  letI : Measure.IsAddHaarMeasure (volume:Measure (RVec n)):=MeasureTheory.isAddHaarMeasure_volume_pi _
  have g:=vEval_good v x hx
  have f:=vEval_facets v x hx hexposed
  have H:=polar_volume_sum (vEval v x) g f (vEval_cont v x) (vEval_injective v x hv)
  have hfinite:=vPolar_finite v x hx
  have hcone:∀ i:I,(volume:Measure (RVec n)) (EvalCone (vEval v x) i)≠∞:=by
    intro i
    have hsub:EvalCone (vEval v x) i⊆evalPolar (vEval v x):=by
      rw [cone_cover _ g f]
      exact subset_iUnion _ i
    exact ne_top_of_le_ne_top hfinite (measure_mono hsub)
  unfold etotal ew volE
  rw [←ENNReal.toReal_sum (fun i _=>hcone i),←H]
  exact ENNReal.toReal_pos (vPolar_pos v x).ne' hfinite

/-- Literal arbitrary Euclidean factor-polytope version of the
interval-product lemma. Distinct listed vertices have supporting
directions (the ordinary exposed-vertex condition for a polytope).
Interior of the actual finite convex hull supplies positive support,
facet nonemptiness and total positive volume, proved above rather
than assumed. The product map is the genuine cone-volume coordinate
map with translated product evals. -/
theorem arbitrary_factor_product (w:I→RVec n)(hv:Function.Injective v)
    (hx:x∈interior (convexHull ℝ (range v)))
    (hexposed:∀ i:I,∃ u:RVec n,u≠0∧∀ j:I,vecDot (v j) u≤vecDot (v i) u)
    {t:ℝ}(ht:t∈Ioo (-1) 1):
    eMap (prodEval (vEval v x) t) (vprod w)=(eMap (vEval v x) w,t):=by
  letI : Measure.IsAddHaarMeasure (volume:Measure (RVec n)):=MeasureTheory.isAddHaarMeasure_volume_pi _
  exact product_map_proved (vEval v x) w (vEval_cont v x) (vEval_good v x hx) ht
    (vEval_facets v x hx hexposed) (vEval_total_pos v x hv hx hexposed)

end GenericVec

#print axioms arbitrary_factor_product
end WinterW
