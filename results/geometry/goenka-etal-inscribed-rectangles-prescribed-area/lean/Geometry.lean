import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace PrescribedRectangle
noncomputable section

abbrev Plane := ℝ×ℝ
instance planeHaar : IsAddHaarMeasure (volume : Measure Plane) := by
  change IsAddHaarMeasure ((volume : Measure ℝ).prod volume)
  infer_instance
def len (p : Plane) := Real.sqrt (p.1^2+p.2^2)
def dot (p q : Plane) := p.1*q.1+p.2*q.2
def sqLen (p : Plane) := p.1^2+p.2^2

theorem sqLen_nonneg (p : Plane) : 0≤sqLen p := by unfold sqLen; positivity
theorem len_nonneg (p : Plane) : 0≤len p := Real.sqrt_nonneg _
theorem len_sq (p : Plane) : len p^2=sqLen p := Real.sq_sqrt (sqLen_nonneg p)
theorem len_pos {p : Plane} (hp : p≠0) : 0<len p := by
  apply Real.sqrt_pos.2
  by_contra! h
  have ha : p.1=0 := by nlinarith
  have hb : p.2=0 := by nlinarith
  exact hp (Prod.ext ha hb)
theorem len_zero : len (0 : Plane)=0 := by simp [len]
theorem len_eq_zero {p : Plane} : len p=0↔p=0 := by
  constructor
  · intro h; by_contra hp; exact (ne_of_gt (len_pos hp)) h
  · rintro rfl; exact len_zero

theorem continuous_len : Continuous len := by unfold len; fun_prop
theorem len_smul (t : ℝ) (p : Plane) : len (t • p)= |t| * len p := by
  unfold len
  change Real.sqrt ((t*p.1)^2+(t*p.2)^2)= |t| * Real.sqrt (p.1^2+p.2^2)
  rw [show (t*p.1)^2+(t*p.2)^2=t^2*(p.1^2+p.2^2) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem len_horizontal {r : ℝ} (hr : 0≤r) : len (r,0)=r := by simp [len,Real.sqrt_sq hr]
theorem len_vertical {r : ℝ} (hr : 0≤r) : len (0,r)=r := by simp [len,Real.sqrt_sq hr]

def ConvexBody (K : Set Plane) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def area (K : Set Plane) : ℝ := volume.real K

def Rectangle (K : Set Plane) (R : ℝ) : Prop :=
  ∃ p u v : Plane,p∈frontier K ∧ p+u∈frontier K ∧ p+v∈frontier K ∧ p+u+v∈frontier K ∧
    dot u v=0 ∧ len u*len v=R ∧ 0<R

theorem body_closed {K : Set Plane} (hK : ConvexBody K) : IsClosed K := hK.1.isClosed
theorem body_meas {K : Set Plane} (hK : ConvexBody K) : MeasurableSet K := (body_closed hK).measurableSet
theorem body_finite {K : Set Plane} (hK : ConvexBody K) : volume K≠⊤ := hK.1.measure_ne_top
theorem body_area_pos {K : Set Plane} (hK : ConvexBody K) : 0<area K := by
  exact ENNReal.toReal_pos (ne_of_gt (measure_pos_of_nonempty_interior volume hK.2.2)) (body_finite hK)

def overlap (K : Set Plane) (v : Plane) : Set Plane := {x | x∈K ∧ x+v∈K}

theorem overlap_closed {K : Set Plane} (hK : IsClosed K) (v : Plane) : IsClosed (overlap K v) :=
  hK.inter (hK.preimage (continuous_id.add continuous_const))
theorem overlap_compact {K : Set Plane} (hK : IsCompact K) (v : Plane) : IsCompact (overlap K v) :=
  hK.of_isClosed_subset (overlap_closed hK.isClosed v) (fun _ hx=>hx.1)
theorem overlap_convex {K : Set Plane} (hK : Convex ℝ K) (v : Plane) : Convex ℝ (overlap K v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hK hx.1 hy.1 ha hb hab,?_⟩
  have hh := hK hx.2 hy.2 ha hb hab
  have he : a • (x+v)+b • (y+v)=a • x+b • y+v := by
    apply Prod.ext
    · change a*(x.1+v.1)+b*(y.1+v.1)=a*x.1+b*y.1+v.1
      nlinarith [congrArg (·*v.1) hab]
    · change a*(x.2+v.2)+b*(y.2+v.2)=a*x.2+b*y.2+v.2
      nlinarith [congrArg (·*v.2) hab]
  rwa [he] at hh

theorem overlap_strict {K : Set Plane} (hK : StrictConvex ℝ K) (v : Plane) :
    StrictConvex ℝ (overlap K v) := by
  intro x hx y hy hxy a b ha hb hab
  have h1 := hK hx.1 hy.1 hxy ha hb hab
  have h2 := hK hx.2 hy.2 (fun h=>hxy (add_right_cancel h)) ha hb hab
  have he : a • (x+v)+b • (y+v)=a • x+b • y+v := by
    apply Prod.ext
    · change a*(x.1+v.1)+b*(y.1+v.1)=a*x.1+b*y.1+v.1
      nlinarith [congrArg (·*v.1) hab]
    · change a*(x.2+v.2)+b*(y.2+v.2)=a*x.2+b*y.2+v.2
      nlinarith [congrArg (·*v.2) hab]
  rw [he] at h2
  rw [show overlap K v=K ∩ (fun x : Plane=>x+v) ⁻¹' K from rfl,interior_inter]
  refine ⟨h1,?_⟩
  have hm : Continuous (fun x : Plane=>x+v) := continuous_id.add continuous_const
  exact mem_interior_iff_mem_nhds.mpr (hm.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h2))

noncomputable def cov (K : Set Plane) (v : Plane) : ℝ := area (overlap K v)

theorem cov_nonneg (K : Set Plane) (v : Plane) : 0≤cov K v := ENNReal.toReal_nonneg
theorem cov_zero (K : Set Plane) : cov K 0=area K := by
  have he : overlap K 0=K := by ext x; simp [overlap]
  rw [cov,he]
theorem cov_le_area {K : Set Plane} (hK : IsCompact K) (v : Plane) : cov K v≤area K :=
  ENNReal.toReal_mono hK.measure_ne_top (measure_mono fun _ hx=>hx.1)
theorem cov_pos_overlap_body {K : Set Plane} (hK : ConvexBody K) {v : Plane} (hv : 0<cov K v) :
    ConvexBody (overlap K v) := by
  refine ⟨overlap_compact hK.1 v,overlap_convex hK.2.1 v,?_⟩
  by_contra h
  have hz : interior (overlap K v)=∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hf : frontier (overlap K v)=overlap K v := by
    rw [frontier,(overlap_closed hK.1.isClosed v).closure_eq,hz,diff_empty]
  have h0 := (overlap_convex hK.2.1 v).addHaar_frontier (μ:=volume)
  rw [hf] at h0
  simp [cov,area,Measure.real,h0] at hv

-- Explicit real rotation and its inverse.
def rot (c s : ℝ) (p : Plane) : Plane := (c*p.1-s*p.2,s*p.1+c*p.2)
theorem rot_add (c s : ℝ) (p q : Plane) : rot c s (p+q)=rot c s p+rot c s q := by
  apply Prod.ext <;> simp [rot] <;> ring
theorem rot_smul (c s t : ℝ) (p : Plane) : rot c s (t • p)=t • rot c s p := by
  apply Prod.ext <;> simp [rot] <;> ring
theorem rot_inv {c s : ℝ} (h : c^2+s^2=1) (p : Plane) : rot c (-s) (rot c s p)=p := by
  apply Prod.ext <;> simp [rot] <;> nlinarith [congrArg (·*p.1) h,congrArg (·*p.2) h]
theorem rot_len {c s : ℝ} (h : c^2+s^2=1) (p : Plane) : len (rot c s p)=len p := by
  unfold len rot
  congr 1
  nlinarith [congrArg (·*p.1^2) h,congrArg (·*p.2^2) h]
theorem rot_dot {c s : ℝ} (h : c^2+s^2=1) (p q : Plane) : dot (rot c s p) (rot c s q)=dot p q := by
  unfold dot rot
  nlinarith [congrArg (·*(p.1*q.1)) h,congrArg (·*(p.2*q.2)) h]

def rotLin (c s : ℝ) (h : c^2+s^2=1) : Plane ≃ₗ[ℝ] Plane where
  toFun := rot c s
  invFun := rot c (-s)
  left_inv := rot_inv h
  right_inv := by
    intro p
    have hh : c^2+(-s)^2=1 := by nlinarith
    simpa using rot_inv hh p
  map_add' := rot_add c s
  map_smul' := rot_smul c s

def rotHomeo (c s : ℝ) (h : c^2+s^2=1) : Plane ≃ₜ Plane where
  toEquiv := (rotLin c s h).toEquiv
  continuous_toFun := by change Continuous (rot c s); unfold rot; fun_prop
  continuous_invFun := by change Continuous (rot c (-s)); unfold rot; fun_prop

theorem rot_measure_preserving {c s : ℝ} (h : c^2+s^2=1) : MeasurePreserving (rot c s) := by
  let z : ℂ := ⟨c,s⟩
  have hz : ‖z‖=1 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (c*c+s*s)=1
    rw [show c*c+s*s=1 by nlinarith,Real.sqrt_one]
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv :=
      {toFun:=fun x=>z*x,invFun:=fun x=>star z*x,
       left_inv:=by
         intro x
         change star z*(z*x)=x
         rw [←mul_assoc,show star z*z=(Complex.normSq z:ℂ) from Complex.normSq_eq_conj_mul_self.symm,Complex.normSq_eq_norm_sq,hz]
         simp,
       right_inv:=by
         intro x
         change z*(star z*x)=x
         rw [←mul_assoc,mul_comm z (star z),show star z*z=(Complex.normSq z:ℂ) from Complex.normSq_eq_conj_mul_self.symm,Complex.normSq_eq_norm_sq,hz]
         simp,
       map_add':=fun x y=>mul_add _ _ _,map_smul':=fun t x=>by simp [Algebra.smul_def,mul_left_comm]},
      norm_map':=fun x=>by simp [norm_mul,hz] }
  have h0 : MeasurePreserving (⇑Complex.measurableEquivRealProd.symm : Plane→ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have h1 : MeasurePreserving (⇑e : ℂ→ℂ) := e.measurePreserving
  have h2 : MeasurePreserving (⇑Complex.measurableEquivRealProd : ℂ→Plane) := Complex.volume_preserving_equiv_real_prod
  have he : (⇑Complex.measurableEquivRealProd : ℂ→Plane) ∘ ((⇑e : ℂ→ℂ) ∘ (⇑Complex.measurableEquivRealProd.symm : Plane→ℂ))=rot c s := by
    funext p
    apply Prod.ext <;> simp [e,z,rot,Complex.mul_re,Complex.mul_im] <;> ring
  refine ⟨by unfold rot; fun_prop,?_⟩
  rw [←he,←Measure.map_map h2.measurable (h1.measurable.comp h0.measurable),←Measure.map_map h1.measurable h0.measurable,h0.map_eq,h1.map_eq,h2.map_eq]

theorem rot_body_preimage {c s : ℝ} (hr : c^2+s^2=1) {K : Set Plane}
    (hK : ConvexBody K) : ConvexBody (rot c s ⁻¹' K) := by
  let e := rotHomeo c s hr
  refine ⟨?_,?_,?_⟩
  · exact e.isCompact_preimage.mpr hK.1
  · exact hK.2.1.linear_preimage (rotLin c s hr).toLinearMap
  · obtain ⟨p,hp⟩ := hK.2.2
    refine ⟨e.symm p,?_⟩
    change e.symm p∈interior (e ⁻¹' K)
    rw [←e.preimage_interior]
    simpa using hp

theorem rot_strict_preimage {c s : ℝ} (hr : c^2+s^2=1) {K : Set Plane}
    (hK : StrictConvex ℝ K) : StrictConvex ℝ (rot c s ⁻¹' K) := by
  intro x hx y hy hxy a b ha hb hab
  let e := rotHomeo c s hr
  have hi : e x≠e y := fun h=>hxy (e.injective h)
  have hh := hK hx hy hi ha hb hab
  rw [←rot_smul c s a,←rot_smul c s b,←rot_add] at hh
  exact (e.preimage_interior K ▸ hh)

theorem rot_area {c s : ℝ} (hr : c^2+s^2=1) (K : Set Plane) :
    area (rot c s ⁻¹' K)=area K := by
  unfold area Measure.real
  exact congrArg ENNReal.toReal ((rot_measure_preserving hr).measure_preimage_equiv (f := (rotHomeo c s hr).toMeasurableEquiv) K)

theorem rot_overlap_preimage {c s : ℝ} (hr : c^2+s^2=1) (K : Set Plane) (v : Plane) :
    overlap (rot c s ⁻¹' K) v=rot c s ⁻¹' overlap K (rot c s v) := by
  ext x
  simp [overlap,rot_add]

theorem rot_cov {c s : ℝ} (hr : c^2+s^2=1) (K : Set Plane) (v : Plane) :
    cov (rot c s ⁻¹' K) v=cov K (rot c s v) := by
  unfold cov
  rw [rot_overlap_preimage hr,rot_area hr]

theorem rot_rectangle {c s : ℝ} (hr : c^2+s^2=1) {K : Set Plane} {R : ℝ}
    (h : Rectangle (rot c s ⁻¹' K) R) : Rectangle K R := by
  obtain ⟨p,u,v,hp,hu,hv,huv,hd,ha,hR⟩ := h
  let e := rotHomeo c s hr
  have hb (x : Plane) (hx : x∈frontier (rot c s ⁻¹' K)) : rot c s x∈frontier K := by
    change x∈frontier (e ⁻¹' K) at hx
    rw [←e.preimage_frontier] at hx
    exact hx
  refine ⟨rot c s p,rot c s u,rot c s v,hb _ hp,?_,?_,?_,?_,?_,hR⟩
  · rw [←rot_add]; exact hb _ hu
  · rw [←rot_add]; exact hb _ hv
  · rw [←rot_add,←rot_add]; exact hb _ huv
  · rwa [rot_dot hr]
  · rwa [rot_len hr,rot_len hr]

#print axioms rot_measure_preserving
end
end PrescribedRectangle
