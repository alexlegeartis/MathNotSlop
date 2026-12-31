import Geometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace PrescribedRectangle
noncomputable section

def translate (K : Set Plane) (p : Plane) : Set Plane := (fun x=>x+p) ⁻¹' K

theorem translate_body {K : Set Plane} (hK : ConvexBody K) (p : Plane) : ConvexBody (translate K p) := by
  let e := Homeomorph.addRight p
  refine ⟨e.isCompact_preimage.mpr hK.1,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    have hh := hK.2.1 hx hy ha hb hab
    change a • (x+p)+b • (y+p)∈K at hh
    have he : a • (x+p)+b • (y+p)=a • x+b • y+p := by
      apply Prod.ext
      · change a*(x.1+p.1)+b*(y.1+p.1)=a*x.1+b*y.1+p.1
        nlinarith [congrArg (·*p.1) hab]
      · change a*(x.2+p.2)+b*(y.2+p.2)=a*x.2+b*y.2+p.2
        nlinarith [congrArg (·*p.2) hab]
    rwa [he] at hh
  · obtain ⟨x,hx⟩ := hK.2.2
    exact ⟨e.symm x,by change e.symm x∈interior (e ⁻¹' K); rw [←e.preimage_interior]; simpa using hx⟩

theorem translate_area (K : Set Plane) (p : Plane) : area (translate K p)=area K := by
  unfold area Measure.real translate
  rw [measure_preimage_add_right]

theorem translate_zero_interior {K : Set Plane} {p : Plane} (hp : p∈interior K) :
    (0:Plane)∈interior (translate K p) := by
  let e := Homeomorph.addRight p
  change (0:Plane)∈interior (e ⁻¹' K)
  rw [←e.preimage_interior]
  simpa [e] using hp

theorem translate_rectangle {K : Set Plane} {p : Plane} {R : ℝ} (h : Rectangle (translate K p) R) :
    Rectangle K R := by
  obtain ⟨x,u,v,hx,hu,hv,huv,hd,ha,hR⟩ := h
  let e := Homeomorph.addRight p
  have hh (z : Plane) (hz : z∈frontier (translate K p)) : z+p∈frontier K := by
    change z∈frontier (e ⁻¹' K) at hz
    rw [←e.preimage_frontier] at hz
    exact hz
  exact ⟨x+p,u,v,hh x hx,by simpa [add_assoc,add_comm,add_left_comm] using hh _ hu,
    by simpa [add_assoc,add_comm,add_left_comm] using hh _ hv,
    by simpa [add_assoc,add_comm,add_left_comm] using hh _ huv,hd,ha,hR⟩

theorem area_smul (t : ℝ) (ht : 0≤t) (K : Set Plane) : area (t•K)=t^2*area K := by
  unfold area Measure.real
  rw [addHaar_smul_of_nonneg volume ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ht _)]
  simp [Module.finrank_prod]

def gaugePlus (K : Set Plane) (ε : ℝ) (x : Plane) :=
  gauge K x + ε*sqLen x

def strictApprox (K : Set Plane) (ε : ℝ) : Set Plane := {x | gaugePlus K ε x≤1}

theorem continuous_gaugePlus {K : Set Plane} (hK : ConvexBody K) (h0 : (0:Plane)∈interior K) (ε : ℝ) :
    Continuous (gaugePlus K ε) := by
  have hg := continuous_gauge hK.2.1 (mem_interior_iff_mem_nhds.mp h0)
  unfold gaugePlus sqLen
  fun_prop

theorem strictApprox_subset {K : Set Plane} (hK : ConvexBody K) (h0 : (0:Plane)∈interior K) {ε : ℝ}
    (hε : 0≤ε) : strictApprox K ε⊆K := by
  intro x hx
  have hg : gauge K x≤1 := by
    have hh := mul_nonneg hε (sqLen_nonneg x)
    change gauge K x+ε*sqLen x≤1 at hx
    linarith
  exact hK.1.isClosed.closure_eq ▸ (gauge_le_one_iff_mem_closure hK.2.1 (mem_interior_iff_mem_nhds.mp h0)).mp hg

theorem strictApprox_strict {K : Set Plane} (hK : ConvexBody K) (h0 : (0:Plane)∈interior K) {ε : ℝ}
    (hε : 0<ε) : StrictConvex ℝ (strictApprox K ε) := by
  intro x hx y hy hxy a b ha hb hab
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  have hg := gauge_add_le hK.2.1 habs (a • x) (b • y)
  rw [gauge_smul_of_nonneg ha.le,gauge_smul_of_nonneg hb.le] at hg
  change gauge K (a • x+b • y)≤a*gauge K x+b*gauge K y at hg
  have hs : sqLen (a • x+b • y)=a*sqLen x+b*sqLen y-a*b*sqLen (x-y) := by
    have he : b=1-a := by linarith
    subst b
    change ((a*x.1+(1-a)*y.1)^2+(a*x.2+(1-a)*y.2)^2)=
      a*(x.1^2+x.2^2)+(1-a)*(y.1^2+y.2^2)-a*(1-a)*((x.1-y.1)^2+(x.2-y.2)^2)
    ring
  have hn : x-y≠0 := sub_ne_zero.mpr hxy
  have hspos : 0<sqLen (x-y) := by rw [←len_sq]; exact pow_pos (len_pos hn) _
  change gauge K x+ε*sqLen x≤1 at hx
  change gauge K y+ε*sqLen y≤1 at hy
  have hlt : gaugePlus K ε (a • x+b • y)<1 := by
    unfold gaugePlus
    rw [hs]
    nlinarith [mul_le_mul_of_nonneg_left hx ha.le,mul_le_mul_of_nonneg_left hy hb.le,
      mul_pos (mul_pos (mul_pos hε ha) hb) hspos]
  have ho : IsOpen {x | gaugePlus K ε x<1} := isOpen_lt (continuous_gaugePlus hK h0 ε) continuous_const
  apply interior_mono (show {x | gaugePlus K ε x<1} ⊆ strictApprox K ε from by intro y hy; change gaugePlus K ε y≤1; exact le_of_lt hy)
  rwa [ho.interior_eq]

theorem strictApprox_body {K : Set Plane} (hK : ConvexBody K) (h0 : (0:Plane)∈interior K) {ε : ℝ}
    (hε : 0<ε) : ConvexBody (strictApprox K ε) := by
  have hf := continuous_gaugePlus hK h0 ε
  have hclosed : IsClosed (strictApprox K ε) := isClosed_le hf continuous_const
  refine ⟨hK.1.of_isClosed_subset hclosed (strictApprox_subset hK h0 hε.le),(strictApprox_strict hK h0 hε).convex,?_⟩
  have ho : IsOpen {x | gaugePlus K ε x<1} := isOpen_lt hf continuous_const
  have hmem : (0:Plane)∈{x | gaugePlus K ε x<1} := by simp [gaugePlus,sqLen,gauge_zero]
  exact ⟨0,interior_mono (show {x | gaugePlus K ε x<1}⊆strictApprox K ε from by intro y hy; change gaugePlus K ε y≤1; exact le_of_lt hy) (by rwa [ho.interior_eq])⟩

theorem sqLen_bound {K : Set Plane} (hK : ConvexBody K) :
    ∃ M : ℝ,0≤M ∧ ∀ x∈K,sqLen x≤M := by
  obtain ⟨p,hp,hmax⟩ := hK.1.exists_isMaxOn (hK.2.2.mono interior_subset)
    (show Continuous sqLen from by unfold sqLen; fun_prop).continuousOn
  exact ⟨sqLen p,sqLen_nonneg p,hmax⟩

theorem inner_scaled_subset {K : Set Plane} (hK : ConvexBody K) {M t ε : ℝ} (hM : 0≤M)
    (hb : ∀ x∈K,sqLen x≤M) (ht : 0≤t) (ht1 : t≤1) (hε : 0≤ε)
    (hbudget : t+ε*M≤1) : t•K⊆strictApprox K ε := by
  rintro x ⟨y,hy,rfl⟩
  have hg := gauge_le_one_of_mem hy
  have hsq : sqLen (t • y)=t^2*sqLen y := by unfold sqLen; simp; ring
  change gauge K (t•y)+ε*sqLen (t•y)≤1
  rw [gauge_smul_of_nonneg ht,hsq]
  have hh : t^2*sqLen y≤M :=
    (mul_le_of_le_one_left (sqLen_nonneg y) (by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)])).trans (hb y hy)
  change t*gauge K y+ε*(t^2*sqLen y)≤1
  linarith [mul_le_mul_of_nonneg_left hg ht,mul_le_mul_of_nonneg_left hh hε]

def factor (n : ℕ) : ℝ := 1-1/((n:ℝ)+2)
def rounding (M : ℝ) (n : ℕ) : ℝ := (1-factor n)/(M+1)
theorem factor_pos (n : ℕ) : 0<factor n := by
  unfold factor
  have hh : 1<(n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact sub_pos.mpr ((div_lt_one (show 0<(n:ℝ)+2 by positivity)).mpr hh)
theorem factor_lt (n : ℕ) : factor n<1 := by
  unfold factor
  exact sub_lt_self _ (by positivity)
theorem factor_tendsto : Tendsto factor atTop (𝓝 1) := by
  have hh : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h' := tendsto_inv_atTop_zero.comp hh
  unfold factor
  simpa [one_div,Function.comp_def] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub h'
theorem rounding_pos {M : ℝ} (hM : 0≤M) (n : ℕ) : 0<rounding M n :=
  div_pos (sub_pos.mpr (factor_lt n)) (by linarith)
theorem rounding_tendsto (M : ℝ) : Tendsto (rounding M) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub factor_tendsto).div_const (M+1)
  unfold rounding
  simpa using h
theorem rounding_budget {M : ℝ} (hM : 0≤M) (n : ℕ) : factor n+rounding M n*M≤1 := by
  unfold rounding
  have hn : 0<M+1 := by linarith
  have hh := (div_mul_cancel₀ (1-factor n) (ne_of_gt hn))
  have hp := sub_pos.mpr (factor_lt n)
  have hnn := div_nonneg hp.le hn.le
  nlinarith

-- Closed-set limiting step: if points on the rounded boundaries tend to x in K,
-- the limit is on the original boundary. An interior limit would have gauge <1.
theorem rounded_boundary_limit {K : Set Plane} (hK : ConvexBody K) (h0 : (0:Plane)∈interior K)
    {e : ℕ→ℝ} (he : Tendsto e atTop (𝓝 0))
    {x : ℕ→Plane} {p : Plane} (hx : Tendsto x atTop (𝓝 p)) (hp : p∈K)
    (hb : ∀ n,x n∈frontier (strictApprox K (e n))) : p∈frontier K := by
  rw [frontier,hK.1.isClosed.closure_eq]
  refine ⟨hp,fun hi=>?_⟩
  have hg : gauge K p<1 := (gauge_lt_one_iff_mem_interior hK.2.1 (mem_interior_iff_mem_nhds.mp h0)).mpr hi
  have hcont := continuous_gauge hK.2.1 (mem_interior_iff_mem_nhds.mp h0)
  have hsq : Continuous sqLen := by unfold sqLen; fun_prop
  have hlim : Tendsto (fun n=>gaugePlus K (e n) (x n)) atTop (𝓝 (gauge K p)) := by
    have h1 := (hcont.continuousAt.tendsto.comp hx).add (he.mul (hsq.continuousAt.tendsto.comp hx))
    simpa [gaugePlus] using h1
  have hf : ∀ᶠ n : ℕ in atTop,gaugePlus K (e n) (x n)<1 := hlim.eventually (Iio_mem_nhds hg)
  have hn : ∀ᶠ n : ℕ in atTop,False := by
    filter_upwards [hf] with n hn
    have ho : IsOpen {y | gaugePlus K (e n) y<1} := isOpen_lt (continuous_gaugePlus hK h0 _) continuous_const
    have hip : x n∈interior (strictApprox K (e n)) := interior_mono
      (show {y | gaugePlus K (e n) y<1}⊆strictApprox K (e n) from by intro y hy; change gaugePlus K (e n) y≤1; exact le_of_lt hy) (by rwa [ho.interior_eq])
    exact (hb n).2 hip
  obtain ⟨_,hfalse⟩ := hn.exists
  exact hfalse

-- Apply the exact strict-convex theorem and compactness to all convex bodies, including R=A/2.
theorem limit_prescribed
    (strict : ∀ K : Set Plane,ConvexBody K→StrictConvex ℝ K→∀ R : ℝ,0<R→R<area K/2→Rectangle K R)
    {K : Set Plane} (hK : ConvexBody K) (h0 : (0:Plane)∈interior K) {R : ℝ} (hR : 0<R) (hR' : R≤area K/2) :
    Rectangle K R := by
  obtain ⟨M,hM,hbound⟩ := sqLen_bound hK
  let K' : ℕ→Set Plane := fun n=>strictApprox K (rounding M n)
  let R' : ℕ→ℝ := fun n=>R*(factor n)^3
  have hb (n : ℕ) : ConvexBody (K' n) := strictApprox_body hK h0 (rounding_pos hM n)
  have hs (n : ℕ) : StrictConvex ℝ (K' n) := strictApprox_strict hK h0 (rounding_pos hM n)
  have hsub (n : ℕ) : K' n⊆K := strictApprox_subset hK h0 (rounding_pos hM n).le
  have hinner (n : ℕ) : factor n • K⊆K' n :=
    inner_scaled_subset hK hM hbound (factor_pos n).le (factor_lt n).le (rounding_pos hM n).le (rounding_budget hM n)
  have hA (n : ℕ) : factor n^2*area K≤area (K' n) := by
    rw [←area_smul _ (factor_pos n).le]
    exact ENNReal.toReal_mono (body_finite (hb n)) (measure_mono (hinner n))
  have hRpos (n : ℕ) : 0<R' n := mul_pos hR (pow_pos (factor_pos n) _)
  have hRlt (n : ℕ) : R' n<area (K' n)/2 := by
    have he : R*factor n^3 < R*factor n^2 := by
      have hh := mul_lt_mul_of_pos_left (factor_lt n) (pow_pos (factor_pos n) 2)
      rw [←pow_succ, mul_one] at hh
      exact mul_lt_mul_of_pos_left hh hR
    have hh := mul_le_mul_of_nonneg_right hR' (sq_nonneg (factor n))
    unfold R'
    nlinarith [hA n]
  choose p v w hp hv hw hvw hdot hlen hpos using fun n=>strict (K' n) (hb n) (hs n) (R' n) (hRpos n) (hRlt n)
  let P : ℕ→(Plane×Plane×Plane) := fun n=>(p n,p n+v n,p n+w n)
  have mem (n : ℕ) {z : Plane} (hz : z∈frontier (K' n)) : z∈K := by
    apply hsub n
    have hh := frontier_subset_closure hz
    rwa [(hb n).1.isClosed.closure_eq] at hh
  have hP (n : ℕ) : P n∈K ×ˢ K ×ˢ K := ⟨mem n (hp n),mem n (hv n),mem n (hw n)⟩
  obtain ⟨q,hq,φ,hφ,hlim⟩ := (hK.1.prod (hK.1.prod hK.1)).tendsto_subseq hP
  let p₀ := q.1
  let v₀ := q.2.1-p₀
  let w₀ := q.2.2-p₀
  have hp' : Tendsto (fun n=>p (φ n)) atTop (𝓝 p₀) := continuous_fst.continuousAt.tendsto.comp hlim
  have hvp : Tendsto (fun n=>p (φ n)+v (φ n)) atTop (𝓝 q.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hwp : Tendsto (fun n=>p (φ n)+w (φ n)) atTop (𝓝 q.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hv' : Tendsto (fun n=>v (φ n)) atTop (𝓝 v₀) := by
    have h := hvp.sub hp'
    simpa [v₀,add_sub_cancel_left] using h
  have hw' : Tendsto (fun n=>w (φ n)) atTop (𝓝 w₀) := by
    have h := hwp.sub hp'
    simpa [w₀,add_sub_cancel_left] using h
  have hlast : Tendsto (fun n=>p (φ n)+v (φ n)+w (φ n)) atTop (𝓝 (p₀+v₀+w₀)) :=
    (hp'.add hv').add hw'
  have he : Tendsto (fun n=>rounding M (φ n)) atTop (𝓝 0) := (rounding_tendsto M).comp hφ.tendsto_atTop
  have hmem (n : ℕ) : p n+v n+w n∈K := by
    have h := frontier_subset_closure (hvw n)
    rw [(hb n).1.isClosed.closure_eq] at h
    exact hsub n h
  have hlastK : p₀+v₀+w₀∈K := hK.1.isClosed.mem_of_tendsto hlast (Filter.Eventually.of_forall fun n=>hmem (φ n))
  have hpB : p₀∈frontier K := rounded_boundary_limit hK h0 he hp' hq.1 (fun n=>hp (φ n))
  have hvB : q.2.1∈frontier K := rounded_boundary_limit hK h0 he hvp hq.2.1 (fun n=>hv (φ n))
  have hwB : q.2.2∈frontier K := rounded_boundary_limit hK h0 he hwp hq.2.2 (fun n=>hw (φ n))
  have hvwB : p₀+v₀+w₀∈frontier K := rounded_boundary_limit hK h0 he hlast hlastK (fun n=>hvw (φ n))
  have hdotlim : Tendsto (fun n=>dot (v (φ n)) (w (φ n))) atTop (𝓝 (dot v₀ w₀)) := by
    unfold dot
    exact ((continuous_fst.continuousAt.tendsto.comp hv').mul (continuous_fst.continuousAt.tendsto.comp hw')).add
      ((continuous_snd.continuousAt.tendsto.comp hv').mul (continuous_snd.continuousAt.tendsto.comp hw'))
  have hdot0 : dot v₀ w₀=0 := tendsto_nhds_unique hdotlim (by simp_rw [hdot]; exact tendsto_const_nhds)
  have hlenlim : Tendsto (fun n=>len (v (φ n))*len (w (φ n))) atTop (𝓝 (len v₀*len w₀)) :=
    (continuous_len.continuousAt.tendsto.comp hv').mul (continuous_len.continuousAt.tendsto.comp hw')
  have hRlim : Tendsto R' atTop (𝓝 R) := by
    have h := (factor_tendsto.pow 3).const_mul R
    simpa [R'] using h
  have hlenR : len v₀*len w₀=R := tendsto_nhds_unique hlenlim (by simp_rw [hlen]; exact hRlim.comp hφ.tendsto_atTop)
  refine ⟨p₀,v₀,w₀,hpB,?_,?_,hvwB,hdot0,hlenR,hR⟩
  · have he : p₀+v₀=q.2.1 := by unfold v₀; abel
    rwa [he]
  · have he : p₀+w₀=q.2.2 := by unfold w₀; abel
    rwa [he]

theorem arbitrary_prescribed_from_strict
    (strict : ∀ K : Set Plane,ConvexBody K→StrictConvex ℝ K→∀ R : ℝ,0<R→R<area K/2→Rectangle K R)
    {K : Set Plane} (hK : ConvexBody K) {R : ℝ} (hR : 0<R) (hR' : R≤area K/2) :
    Rectangle K R := by
  obtain ⟨p,hp⟩ := hK.2.2
  have h := limit_prescribed strict (translate_body hK p) (translate_zero_interior hp) hR
    (by rw [translate_area]; exact hR')
  exact translate_rectangle h

#print axioms arbitrary_prescribed_from_strict
end
end PrescribedRectangle
