import Boundary
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

def Nearest (s : Finset E) (x q : E) : Prop := q∈hull s ∧ ∀ y∈hull s,sq (x-q)≤sq (x-y)

theorem nearest_exists {s : Finset E} (hs : s.Nonempty) (x : E) : ∃ q, Nearest s x q := by
  have hc : Continuous (fun q : E=>sq (x-q)) := (continuous_const.sub continuous_id).norm.pow 2
  obtain ⟨q,hq,hmin⟩ := (compact_hull s).exists_isMinOn (hull_nonempty hs) hc.continuousOn
  exact ⟨q,hq,fun y hy=>hmin hy⟩

theorem nearest_inner {s : Finset E} {x q y : E} (hq : Nearest s x q) (hy : y∈hull s) :
    ⟪x-q,y-q⟫_ℝ≤0 := by
  by_contra! h
  let v := ⟪x-q,y-q⟫_ℝ
  let D := sq (y-q)
  let t := min 1 (v/(D+1))
  have hD : 0≤D := sq_nonneg' _
  have ht : 0 < t := lt_min (by norm_num) (div_pos h (by positivity))
  have ht1 : t≤1 := min_le_left ..
  have ht2 : t≤v/(D+1) := min_le_right ..
  have htD : t*D≤v := by
    have H := (le_div_iff₀ (show 0<D+1 by positivity)).1 ht2
    linarith
  have hz : (1-t)•q+t•y∈hull s := (convex_iff_add_mem.mp (convex_convexHull ℝ _)) hq.1 hy (sub_nonneg.mpr ht1) ht.le (by ring)
  have H := hq.2 _ hz
  have heq : x-((1-t)•q+t•y)=(x-q)-t•(y-q) := by module
  rw [heq,sq_sub (x-q) (t•(y-q)),sq_smul,real_inner_smul_right] at H
  dsimp [v,D] at htD
  have hh : 0 < t*⟪x-q,y-q⟫_ℝ := mul_pos ht h
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr htD)]

theorem project_ineq {s : Finset E} {x q y : E} (hq : Nearest s x q) (hy : y∈hull s) :
    sq (x-q)+sq (q-y)≤sq (x-y) := by
  have H := nearest_inner hq hy
  have heq : x-y=(x-q)-(y-q) := by abel
  rw [heq,sq_sub (x-q) (y-q),sq_sub_comm q y]
  linarith

def supp (s : Finset E) (w : E→ℝ) : Finset E := s.filter (fun i=>0 < w i)

theorem supp_subset (s : Finset E) (w : E→ℝ) : supp s w⊆s := filter_subset ..

theorem bary_supp {s : Finset E} {w : E→ℝ} {x : E} (hw : Bary s w x) : Bary (supp s w) w x := by
  have h0 : ∀ i∈s,i∉supp s w → w i=0 := by
    intro i hi h
    have := hw.1 i hi
    by_contra! hh; exact h (mem_filter.mpr ⟨hi,lt_of_le_of_ne this hh.symm⟩)
  refine ⟨fun i hi=>hw.1 i ((supp_subset s w) hi),?_,?_⟩
  · rw [sum_subset (supp_subset s w) h0,hw.2.1]
  · rw [sum_subset (supp_subset s w) (fun i hi hn=>by rw [h0 i hi hn,zero_smul]),hw.2.2]

theorem nearest_support_inner {s : Finset E} {x q : E} (hq : Nearest s x q) {w : E→ℝ} (hw : Bary s w q) :
    ∀ i∈supp s w,⟪x-q,i-q⟫_ℝ=0 := by
  let t := supp s w
  have hw' := bary_supp hw
  have hnon : ∀ i∈t, 0≤ -(w i*⟪x-q,i-q⟫_ℝ) := by
    intro i hi
    have h := nearest_inner hq (vertex_hull (supp_subset s w hi))
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw'.1 i hi) h)
  have hs : ∑ i∈t, -(w i*⟪x-q,i-q⟫_ℝ)=0 := by
    have H := bary_diff_sum (y:=q) hw'.2.1 hw'.2.2
    have H' : ∑ i∈t,w i•(i-q)=(0:E) := by simpa using H
    have he := congrArg (fun z=>⟪x-q,z⟫_ℝ) H'
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at he
    rw [sum_neg_distrib,he,neg_zero]
  intro i hi
  have hi' := (sum_eq_zero_iff_of_nonneg hnon).mp hs i hi
  have hp := (mem_filter.mp hi).2
  exact (mul_eq_zero.mp (neg_eq_zero.mp hi')).resolve_left hp.ne'

theorem nearest_support_orth {s : Finset E} {x q z : E} (hq : Nearest s x q) {w : E→ℝ} (hw : Bary s w q)
    (hz : z∈hull (supp s w)) : ⟪x-q,z-q⟫_ℝ=0 := by
  obtain ⟨u,hu⟩:=mem_hull_iff.mp hz
  rw [←bary_diff_sum hu.2.1 hu.2.2,inner_sum]
  apply sum_eq_zero
  intro i hi; rw [real_inner_smul_right,nearest_support_inner hq hw i hi,mul_zero]

theorem pythagoras_support {s : Finset E} {x q z : E} (hq : Nearest s x q) {w : E→ℝ} (hw : Bary s w q)
    (hz : z∈hull (supp s w)) : sq (x-z)=sq (x-q)+sq (q-z) := by
  have H := nearest_support_orth hq hw hz
  have hEq : x-z=(x-q)-(z-q) := by abel
  rw [hEq,sq_sub,H,sq_sub_comm q z]; ring

end BF
