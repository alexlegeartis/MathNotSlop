import Project
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

def dir (s : Finset E) (x : E) : Submodule ℝ E := Submodule.span ℝ ((fun i=>i-x) '' (s:Set E))

theorem hull_dir {s : Finset E} {x y : E} (hy : y∈hull s) : y-x∈dir s x := by
  obtain ⟨w,hw⟩:=mem_hull_iff.mp hy
  rw [←bary_diff_sum hw.2.1 hw.2.2]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

def AffWeights (s : Finset E) (u : E→ℝ) (b : E) : Prop := ∑ i∈s,u i=1 ∧ ∑ i∈s,u i•i=b

theorem shift_weights {s : Finset E} {x d : E} {w : E→ℝ} (hw : Bary s w x) (hd : d∈dir s x) (t : ℝ) :
    ∃ u, AffWeights s u (x+t•d) := by
  obtain ⟨v,hv⟩:=(Submodule.mem_span_image_finset_iff_exists_fun' ℝ (v:=fun i : E=>i-x) (s:=s)).mp hd
  let S := ∑ i∈s,v i
  let u := fun i=>(1-t*S)*w i+t*v i
  have HV : ∑ i∈s,v i•i=d+S•x := by
    simp_rw [smul_sub] at hv
    rw [sum_sub_distrib,←sum_smul] at hv
    exact eq_add_of_sub_eq hv
  refine ⟨u,?_,?_⟩
  · dsimp [u]; rw [sum_add_distrib,←mul_sum,←mul_sum,hw.2.1,mul_one]; ring
  · dsimp [u]; simp_rw [add_smul,mul_smul]
    rw [sum_add_distrib,←smul_sum,←smul_sum,hw.2.2,HV]
    module

-- If the trial point has a negative affine coordinate, the first zero on
-- the straight segment from a positive barycentric vector lies in a deletion hull.
theorem ray_boundary {s : Finset E} {x b : E} {w u : E→ℝ} (hw : Bary s w x)
    (hu : AffWeights s u b) (hp : ∀ i∈s,0<w i) (hneg : ∃ i∈s,u i < 0) :
    ∃ i∈s,∃ t:ℝ,0<t ∧ t≤1 ∧ x+t•(b-x)∈hull (s.erase i) := by
  let bad := s.filter (fun i=>u i < 0)
  have hbad : bad.Nonempty := by obtain ⟨i,hi,hui⟩:=hneg; exact ⟨i,mem_filter.mpr ⟨hi,hui⟩⟩
  obtain ⟨i,hi,hmin⟩:=bad.exists_min_image (fun j=>w j/(w j-u j)) hbad
  have hi' := mem_filter.mp hi
  let t := w i/(w i-u i)
  have hden : 0<w i-u i := by linarith [hp i hi'.1,hi'.2]
  have ht : 0<t := div_pos (hp i hi'.1) hden
  have ht1 : t≤1 := (div_le_iff₀ hden).2 (by linarith [hi'.2])
  let v : E→ℝ := fun j=>(1-t)*w j+t*u j
  have hv0 : ∀ j∈s,0≤v j := by
    intro j hj
    by_cases h : u j < 0
    · have hJ : j∈bad := mem_filter.mpr ⟨hj,h⟩
      have hjden : 0<w j-u j := by linarith [hp j hj,h]
      have H := (le_div_iff₀ hjden).1 (hmin j hJ)
      dsimp [v]; dsimp [t] at *; linarith
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hw.1 j hj)) (mul_nonneg ht.le (not_lt.mp h))
  have hvsum : ∑ j∈s,v j=1 := by
    dsimp [v]; rw [sum_add_distrib,←mul_sum,←mul_sum,hw.2.1,hu.1]; ring
  have hvx : ∑ j∈s,v j•j=x+t•(b-x) := by
    dsimp [v]; simp_rw [add_smul,mul_smul]
    rw [sum_add_distrib,←smul_sum,←smul_sum,hw.2.2,hu.2]; module
  have hvi : v i=0 := by dsimp [v,t]; field_simp [hden.ne']; ring
  exact ⟨i,hi'.1,t,ht,ht1,erase_bary ⟨hv0,hvsum,hvx⟩ hi'.1 hvi⟩

theorem proj_trial_comparison {s : Finset E} {x q y b : E} (hq : Nearest s x q) (hy : y∈hull s) :
    sq (q-b)≤sq (y-b)+sq (x-b) := by
  have H := project_ineq hq hy
  have hq' : q-b=(q-x)+(x-b) := by abel
  have hy' : y-b=(y-x)+(x-b) := by abel
  have hinner : ⟪q-x,x-b⟫_ℝ-⟪y-x,x-b⟫_ℝ=⟪q-y,x-b⟫_ℝ := by rw [←inner_sub_left,show (q-x)-(y-x)=q-y by abel]
  rw [hq',hy',sq_add,sq_add,sq_sub_comm q x,sq_sub_comm y x]
  have hc := real_inner_le_norm (q-y) (x-b)
  unfold sq at *
  nlinarith [sq_nonneg (‖q-y‖-‖x-b‖)]

theorem proj_ray_comparison {s : Finset E} {x q b : E} {t : ℝ} (ht : 0<t) (ht1 : t≤1)
    (hq : Nearest s x q) (hy : x+t•(b-x)∈hull s) : sq (q-b)≤sq (x-b) := by
  have H := nearest_inner hq hy
  have hEq : x+t•(b-x)-q=(x-q)+t•(b-x) := by abel
  rw [hEq,inner_add_right,inner_self_sq,real_inner_smul_right] at H
  have hI : ⟪q-x,b-x⟫_ℝ= -⟪x-q,b-x⟫_ℝ := by rw [←neg_sub,inner_neg_left]
  have hnon : 0≤⟪q-x,b-x⟫_ℝ := by
    by_contra! h
    nlinarith [sq_nonneg' (x-q),mul_neg_of_pos_of_neg ht h]
  have hbound : sq (q-x)≤⟪q-x,b-x⟫_ℝ := by
    rw [sq_sub_comm q x]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hnon]
  have hEq2 : q-b=(q-x)-(b-x) := by abel
  rw [hEq2,sq_sub,sq_sub_comm b x]
  linarith

section Finite
variable [FiniteDimensional ℝ E]

def radial (s : Finset E) (x : E) : E := (dir s x).starProjection x

theorem radial_mem (s : Finset E) (x : E) : radial s x∈dir s x := (dir s x).starProjection_apply_mem x

theorem radial_inner (s : Finset E) (x : E) {u : E} (hu : u∈dir s x) : ⟪x,u⟫_ℝ=⟪radial s x,u⟫_ℝ := by
  have h := (dir s x).starProjection_inner_eq_zero x u hu
  change ⟪x-radial s x,u⟫_ℝ=0 at h
  rw [inner_sub_left] at h; linarith

theorem radial_self (s : Finset E) (x : E) : ⟪x,radial s x⟫_ℝ=sq (radial s x) := by rw [radial_inner s x (radial_mem s x),inner_self_sq]

def trial (s : Finset E) (x : E) (c : ℝ) : E := x+(c/(1-c))•radial s x

def cost (x u : E) (R c : ℝ) : ℝ := sq (x-u)+c*(R-sq u)

theorem trial_cost {s : Finset E} {x u : E} (hu : u∈hull s) {c R : ℝ} (hc : c<1) :
    cost x u R c=(1-c)*sq (u-trial s x c)+c*(R-sq x)-(c^2/(1-c))*sq (radial s x) := by
  have h0 : 1-c≠0 := by linarith
  have hi := radial_inner s x (hull_dir (x:=x) hu)
  have hEq : u=x+(u-x) := by abel
  have hEq' : u-trial s x c=(u-x)-(c/(1-c))•radial s x := by unfold trial; abel
  have hU : sq u=sq x+2*⟪x,u-x⟫_ℝ+sq (u-x) := by
    conv_lhs => rw [hEq,sq_add]
  have hI : ⟪u-x,radial s x⟫_ℝ=⟪x,u-x⟫_ℝ := (real_inner_comm _ _).trans hi.symm
  unfold cost
  rw [sq_sub_comm x u,hEq',sq_sub (u-x) ((c/(1-c))•radial s x),sq_smul,real_inner_smul_right,hI,hU]
  field_simp [h0]
  <;> ring

theorem trial_norm (s : Finset E) (x : E) (c : ℝ) :
    sq (trial s x c)=sq x+(2*(c/(1-c))+(c/(1-c))^2)*sq (radial s x) := by
  unfold trial; rw [sq_add,sq_smul,real_inner_smul_right,radial_self]; ring

theorem trial_diff (s : Finset E) (x : E) (c : ℝ) : sq (x-trial s x c)=(c/(1-c))^2*sq (radial s x) := by
  unfold trial; rw [show x-(x+(c/(1-c))•radial s x)= -((c/(1-c))•radial s x) by abel,sq_neg,sq_smul]

end Finite
end BF
