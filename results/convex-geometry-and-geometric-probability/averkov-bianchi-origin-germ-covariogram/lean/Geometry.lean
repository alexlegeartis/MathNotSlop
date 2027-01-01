import MatrixRecovery
import ConvexBodyLocal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
namespace Covariogram
noncomputable section

/-- Full-dimensional nonempty compact convex sets, with their actual
Hausdorff metric. -/
abbrev Body (d : ℕ) := {K : ConvexBody (E d) // (interior (K : Set (E d))).Nonempty}
def carrier {d : ℕ} (K : Body d) : Set (E d) := K.val.carrier

def transSet {d : ℕ} (S : Set (E d)) (a : E d) : Set (E d) := (fun x=>x+a) '' S

def pointOpp {d : ℕ} (S : Set (E d)) : Set (E d) := (fun x=> -x) '' S

def covar {d : ℕ} (K : Body d) (x : E d) : ℝ :=
  (volume (carrier K ∩ transSet (carrier K) x)).toReal

def volumeR {d : ℕ} (S : Set (E d)) : ℝ := (volume S).toReal

def Congruent {d : ℕ} (K H : Body d) : Prop :=
  ∃ a : E d, carrier H=transSet (carrier K) a ∨ carrier H=transSet (pointOpp (carrier K)) a

def Germ {d : ℕ} (K H : Body d) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∀ x : E d, ‖x‖<ε→covar K x=covar H x

def Offsets {d n : ℕ} (u : Fin n→E d) (h : Fin n→ℝ) : Set (E d) :=
  {x|∀ i,⟪u i,x⟫≤h i}

/-- Each entry is an actual distinct facet, witnessed by a contact point
strictly satisfying all the other supporting inequalities. -/
structure PolyData {d : ℕ} (K : Body d) (n : ℕ) where
  u : Fin n→E d
  h : Fin n→ℝ
  unit : ∀ i,‖u i‖=1
  inj : Function.Injective u
  halfspaces : carrier K=Offsets u h
  facet : ∀ i,∃ x,⟪u i,x⟫=h i ∧ ∀ j,j≠i→⟪u j,x⟫<h j

def Ridge {d n : ℕ} {K : Body d} (P : PolyData K n) (i j : Fin n) : Prop :=
  i≠j ∧ ∃ x : E d, ⟪P.u i,x⟫=P.h i ∧ ⟪P.u j,x⟫=P.h j ∧
    ∀ k,k≠i→k≠j→⟪P.u k,x⟫<P.h k

def GoodPoly {d n : ℕ} {K : Body d} (P : PolyData K n) : Prop :=
  PairSeparate (forms P.u) ∧ TripleSeparate (forms P.u) ∧
    ∀ i j,Ridge P i j→0<⟪P.u i,P.u j⟫

def Good {d : ℕ} (K : Body d) : Prop := ∃ (n : ℕ) (P : PolyData K n),GoodPoly P

theorem transSet_mem {d : ℕ} {S : Set (E d)} {a x : E d} :
    x∈transSet S a ↔ x-a∈S := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hx
    refine ⟨x-a,hx,?_⟩
    abel

theorem covar_zero {d : ℕ} (K : Body d) : covar K 0=volumeR (carrier K) := by
  simp [covar,volumeR,transSet]

theorem centered_intersection {d n : ℕ} {K : Body d} (P : PolyData K n)
    (x : E d) (t : ℝ) (ht : 0≤t) :
    transSet (carrier K ∩ transSet (carrier K) (t•x)) ((-t/2)•x)=
    Offsets P.u (fun i=>P.h i-t/2*|⟪P.u i,x⟫|) := by
  ext y
  simp only [transSet_mem,mem_inter_iff,P.halfspaces,Offsets,mem_setOf_eq]
  have h1 (i : Fin n) : ⟪P.u i,y-(-t/2)•x⟫=⟪P.u i,y⟫+t/2*⟪P.u i,x⟫ := by
    simp [inner_sub_right,inner_smul_right]
    ring
  have h2 (i : Fin n) : ⟪P.u i,y-(-t/2)•x-t•x⟫=⟪P.u i,y⟫-t/2*⟪P.u i,x⟫ := by
    simp [inner_sub_right,inner_smul_right]
    ring
  simp only [h1,h2]
  constructor
  · rintro ⟨h₁,h₂⟩ i
    rcases le_total 0 ⟪P.u i,x⟫ with h|h
    · rw [abs_of_nonneg h]; linarith [h₁ i]
    · rw [abs_of_nonpos h]; linarith [h₂ i]
  · intro h
    constructor <;> intro i
    · have h' := mul_le_mul_of_nonneg_left (le_abs_self ⟪P.u i,x⟫) (show 0≤t/2 by positivity)
      linarith [h i]
    · have h' := mul_le_mul_of_nonneg_left (neg_le_abs ⟪P.u i,x⟫) (show 0≤t/2 by positivity)
      linarith [h i]

theorem volumeR_trans {d : ℕ} (S : Set (E d)) (a : E d) :
    volumeR (transSet S a)=volumeR S := by
  unfold volumeR transSet
  simp only [image_add_right, measure_preimage_add_right]

theorem covar_offsets {d n : ℕ} {K : Body d} (P : PolyData K n)
    (x : E d) (t : ℝ) (ht : 0≤t) :
    covar K (t•x)=volumeR (Offsets P.u (fun i=>P.h i-t/2*|⟪P.u i,x⟫|)) := by
  rw [← centered_intersection P x t ht,volumeR_trans]
  rfl

/-- The classical volume Hessian: the actual offset volume, the gradient
given by facet areas, and half the Hessian as second Taylor coefficient.
Separate kernel and ridge facts are exactly Izmestiev's theorem. -/
structure HessianData {d n : ℕ} {K : Body d} (P : PolyData K n) where
  A : Fin n→ℝ
  M : Fin n→Fin n→ℝ
  areas_pos : ∀ i,0<A i
  sym : ∀ i j,M i j=M j i
  nonneg : ∀ i j,i≠j→0≤M i j
  positive_iff : ∀ i j,i≠j→(0<M i j↔Ridge P i j)
  parallel_zero : ∀ i j,i≠j→(P.u i=P.u j ∨ P.u i= -P.u j)→M i j=0
  kernel : ∀ i (x : E d), (∑ j,M i j*⟪P.u j,x⟫)=0
  taylor : ∀ z : Fin n→ℝ,
    Tendsto (fun t : ℝ =>
      (volumeR (Offsets P.u (fun i=>P.h i+t*z i)) - volumeR (carrier K) -
      t*(∑ i,A i*z i)-t^2/2*(∑ i,∑ j,M i j*z i*z j))/t^2)
      (𝓝[>] 0) (𝓝 0)

/-- Centered intersection and the prior volume Taylor expansion give the
two directional coefficients of the actual covariogram. -/
theorem covar_expansion {d n : ℕ} {K : Body d} {P : PolyData K n}
    (H : HessianData P) (x : E d) :
    Tendsto (fun t : ℝ =>
      (covar K (t•x)-volumeR (carrier K) -
        t*(-(∑ i,H.A i*|⟪P.u i,x⟫|)/2) -
        t^2*(absQuad (forms P.u) H.M x/8))/t^2) (𝓝[>] 0) (𝓝 0) := by
  let z := fun i=> -|⟪P.u i,x⟫|/2
  have ht := H.taylor z
  apply ht.congr'
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin] with t htpos
  have hdir (i : Fin n) : P.h i+t*z i=P.h i-t/2*|⟪P.u i,x⟫| := by unfold z; ring
  simp_rw [hdir]
  rw [← covar_offsets P x t htpos.le]
  have hlin : (∑ i,H.A i*z i)= -(∑ i,H.A i*|⟪P.u i,x⟫|)/2 := by
    rw [neg_div,Finset.sum_div,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold z
    ring
  have hquad : (∑ i,∑ j,H.M i j*z i*z j)=absQuad (forms P.u) H.M x/4 := by
    unfold absQuad
    simp only [forms_apply]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold z
    ring
  rw [hlin,hquad]
  ring

theorem t_smul_locally {d : ℕ} (x : E d) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ‖t•x‖<ε := by
  have h : Tendsto (fun t : ℝ=>‖t•x‖) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ=>‖t•x‖) 0 from by fun_prop).tendsto
  exact (h.eventually (Iio_mem_nhds hε)).filter_mono nhdsWithin_le_nhds

/-- The first directional coefficient is determined by the germ; applies
    directly to the classical projection/brightness derivative. -/
theorem germ_derivative_unique {d : ℕ} {K H : Body d}
    (h : Germ K H) (u : E d) (a b : ℝ)
    (hK : HasDerivWithinAt (fun t : ℝ=>covar K (t•u)) a (Set.Ici 0) 0)
    (hH : HasDerivWithinAt (fun t : ℝ=>covar H (t•u)) b (Set.Ici 0) 0) :
    a=b := by
  obtain ⟨ε,hε,hg⟩ := h
  have hnorm : Tendsto (fun t : ℝ=>‖t•u‖) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ=>‖t•u‖) (0:ℝ) from by fun_prop).tendsto
  have hev : (fun t : ℝ=>covar K (t•u))=ᶠ[𝓝[Set.Ici 0] 0] (fun t=>covar H (t•u)) :=
    ((hnorm.eventually (Iio_mem_nhds hε)).filter_mono nhdsWithin_le_nhds).mono (fun t ht=>hg _ ht)
  have he := hK.congr_of_eventuallyEq_of_mem hev.symm (Set.mem_Ici.mpr (le_refl (0:ℝ)))
  exact (he.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans (hH.derivWithin (uniqueDiffWithinAt_Ici _))

theorem coefficient_unique (f g : ℝ→ℝ) (v a b a' b' : ℝ)
    (hfg : f=ᶠ[𝓝[>] (0:ℝ)] g)
    (hf : Tendsto (fun t=>(f t-v-t*a-t^2*b)/t^2) (𝓝[>] 0) (𝓝 0))
    (hg : Tendsto (fun t=>(g t-v-t*a'-t^2*b')/t^2) (𝓝[>] 0) (𝓝 0)) :
    a=a' ∧ b=b' := by
  have hs : Tendsto (fun t : ℝ=>((a'-a)/t+(b'-b))) (𝓝[>] 0) (𝓝 0) := by
    have hh := hf.sub hg
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hfg,show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin] with t h₁ h₂
    rw [h₁]
    field_simp
    <;> ring
  have h0 : Tendsto (fun t : ℝ=>t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : a'-a=0 := by
    have h := h0.mul hs
    rw [mul_zero] at h
    have h' : Tendsto (fun t : ℝ=>(a'-a)+t*(b'-b)) (𝓝[>] 0) (𝓝 0) := by
      apply h.congr'
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin] with t ht
      field_simp
      <;> ring
    have h'' : Tendsto (fun t : ℝ=>(a'-a)+t*(b'-b)) (𝓝[>] 0) (𝓝 (a'-a)) := by
      simpa using (tendsto_const_nhds.add (h0.mul_const (b'-b)))
    exact tendsto_nhds_unique h'' h'
  have hb : b'-b=0 := by
    simpa [ha] using hs
  exact ⟨(sub_eq_zero.mp ha).symm,(sub_eq_zero.mp hb).symm⟩

theorem germ_quadratic {d n m : ℕ} {K H : Body d} {P : PolyData K n}
    {Q : PolyData H m} (HP : HessianData P) (HQ : HessianData Q) (h : Germ K H) :
    ∀ x, absQuad (forms P.u) HP.M x=absQuad (forms Q.u) HQ.M x := by
  rcases h with ⟨ε,hε,hg⟩
  have hv : volumeR (carrier K)=volumeR (carrier H) := by
    have h := hg 0 (by simpa using hε)
    simpa [covar_zero] using h
  intro x
  have he : (fun t : ℝ=>covar K (t•x))=ᶠ[𝓝[>] (0:ℝ)] (fun t=>covar H (t•x)) :=
    (t_smul_locally x hε).mono (fun t ht=>hg _ ht)
  have h1 := covar_expansion HP x
  have h2 := covar_expansion HQ x
  rw [← hv] at h2
  have hh := (coefficient_unique _ _ _ _ _ _ _ he h1 h2).2
  linarith
end
end Covariogram
