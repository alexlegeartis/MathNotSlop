import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

def hull (s : Finset E) : Set E := convexHull ℝ (s : Set E)
def sq (x : E) : ℝ := ‖x‖^2
def A (n k : ℕ) : ℝ := ((n:ℝ)-(k:ℝ))/((n:ℝ)*((k:ℝ)+1))
def Bary (s : Finset E) (w : E→ℝ) (x : E) : Prop :=
  (∀ i∈s, 0≤w i) ∧ ∑ i∈s,w i=1 ∧ ∑ i∈s,w i • i=x

theorem sq_nonneg' (x : E) : 0≤sq x := sq_nonneg _
theorem sq_eq_zero {x : E} : sq x=0 ↔ x=0 := by simp [sq]
theorem sq_sub (x y : E) : sq (x-y)=sq x-2*⟪x,y⟫_ℝ+sq y := norm_sub_sq_real _ _
theorem sq_add (x y : E) : sq (x+y)=sq x+2*⟪x,y⟫_ℝ+sq y := norm_add_sq_real _ _
theorem sq_neg (x : E) : sq (-x)=sq x := by simp [sq]
theorem sq_sub_comm (x y : E) : sq (x-y)=sq (y-x) := by rw [←neg_sub,sq_neg]
theorem sq_smul (t : ℝ) (x : E) : sq (t•x)=t^2*sq x := by simp [sq,norm_smul,mul_pow]
theorem inner_self_sq (x : E) : ⟪x,x⟫_ℝ=sq x := real_inner_self_eq_norm_sq _

theorem mem_hull_iff {s : Finset E} {x : E} : x∈hull s ↔ ∃ w, Bary s w x := Finset.mem_convexHull'
theorem hull_mono {s t : Finset E} (h : s⊆t) : hull s⊆hull t := convexHull_mono h
theorem vertex_hull {s : Finset E} {x : E} (hx : x∈s) : x∈hull s := subset_convexHull ℝ _ hx
theorem compact_hull (s : Finset E) : IsCompact (hull s) := s.finite_toSet.isCompact_convexHull ℝ
theorem hull_nonempty {s : Finset E} (hs : s.Nonempty) : (hull s).Nonempty := by obtain ⟨x,hx⟩:=hs; exact ⟨x,vertex_hull hx⟩
theorem hull_nonempty_finset {s : Finset E} {x : E} (hx : x∈hull s) : s.Nonempty := by
  obtain ⟨w,_,hw,_⟩ := mem_hull_iff.mp hx
  by_contra! h; rw [h,sum_empty] at hw; norm_num at hw

theorem sum_inner_weight {s : Finset E} {w : E→ℝ} {x y : E} (h : ∑ i∈s,w i • i=x) :
    ∑ i∈s,w i*⟪y,i⟫_ℝ=⟪y,x⟫_ℝ := by rw [←h,inner_sum]; simp only [real_inner_smul_right]

theorem bary_diff_sum {s : Finset E} {w : E→ℝ} {x y : E} (hw : ∑i∈s,w i=1) (hx : ∑i∈s,w i•i=x) :
    ∑ i∈s,w i•(i-y)=x-y := by simp_rw [smul_sub]; rw [sum_sub_distrib,hx,←sum_smul,hw,one_smul]

theorem variance {s : Finset E} {w : E→ℝ} {x : E} (hw : ∑ i∈s,w i=1) (hx : ∑ i∈s,w i•i=x) :
    ∑ i∈s,w i*sq (i-x)=(∑ i∈s,w i*sq i)-sq x := by
  simp only [sq_sub]
  simp_rw [mul_add,mul_sub]
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,hw,one_mul]
  have h : ∑ i∈s,w i*(2*⟪i,x⟫_ℝ)=2*sq x := by
    calc
      (∑ i∈s,w i*(2*⟪i,x⟫_ℝ)) = ∑ i∈s,2*(w i*⟪x,i⟫_ℝ) := by
        apply sum_congr rfl; intro i hi; rw [real_inner_comm i x]; ring
      _ = 2*(∑ i∈s,w i*⟪x,i⟫_ℝ) := by rw [mul_sum]
      _ = _ := by rw [sum_inner_weight hx,inner_self_sq]
  rw [h]; ring

theorem variance_bound {s : Finset E} {w : E→ℝ} {x : E} (hx : Bary s w x) {R : ℝ} (hR : ∀ i∈s,sq i≤R) :
    ∑ i∈s,w i*sq (i-x)≤R-sq x := by
  rw [variance hx.2.1 hx.2.2]
  apply sub_le_sub_right
  calc
    (∑ i∈s,w i*sq i)≤∑ i∈s,w i*R := sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hR i hi) (hx.1 i hi))
    _=R := by rw [←sum_mul,hx.2.1,one_mul]

theorem residual_nonneg {s : Finset E} {x : E} (hx : x∈hull s) {R : ℝ} (hR : ∀ i∈s,sq i≤R) : 0≤R-sq x := by
  obtain ⟨w,hw⟩:=mem_hull_iff.mp hx
  exact le_trans (sum_nonneg (fun i hi=>mul_nonneg (hw.1 i hi) (sq_nonneg' _))) (variance_bound hw hR)

theorem hull_sq_le {s : Finset E} {x : E} (hx : x∈hull s) {R : ℝ} (hR : ∀ i∈s,sq i≤R) : sq x≤R := sub_nonneg.mp (residual_nonneg hx hR)

theorem erase_bary {s : Finset E} {w : E→ℝ} {x i : E} (hx : Bary s w x) (hi : i∈s) (hz : w i=0) : x∈hull (s.erase i) := by
  apply mem_hull_iff.mpr
  refine ⟨w,fun j hj=>hx.1 j (mem_of_mem_erase hj),?_,?_⟩
  · have H := sum_erase_add _ hi (f:=w); rw [hz,add_zero,hx.2.1] at H; exact H
  · have H := sum_erase_add _ hi (f:=fun a=>w a•a); rw [hz,zero_smul,add_zero,hx.2.2] at H; exact H

theorem bary_weight_lt_one {s : Finset E} {w : E→ℝ} {x i : E} (hx : Bary s w x) (hi : i∈s)
    (hcard : 2≤s.card) (hp : ∀ j∈s,0<w j) : w i<1 := by
  have hn : (s.erase i).Nonempty := by rw [←card_pos,card_erase_of_mem hi]; omega
  obtain ⟨j,hj⟩:=hn
  have hsum : 0<∑ a∈s.erase i,w a := sum_pos (fun a ha=>hp a (mem_of_mem_erase ha)) ⟨j,hj⟩
  have H := sum_erase_add _ hi (f:=w); rw [hx.2.1] at H; linarith

theorem bary_renorm {s : Finset E} {w : E→ℝ} {x i : E} (hx : Bary s w x) (hi : i∈s)
    (hlt : w i<1) : (1/(1-w i)) • (x-w i•i) ∈ hull (s.erase i) := by
  apply mem_hull_iff.mpr
  refine ⟨fun j=>(1/(1-w i))*w j,fun j hj=>mul_nonneg (by positivity) (hx.1 j (mem_of_mem_erase hj)),?_,?_⟩
  · have H := sum_erase_add _ hi (f:=w); rw [hx.2.1] at H
    have H' : ∑ a∈s.erase i,w a=1-w i := by linarith
    rw [←mul_sum,H']; field_simp [show 1-w i≠0 by linarith]
  · simp only [mul_smul,←smul_sum]
    have H := sum_erase_add _ hi (f:=fun j=>w j•j); rw [hx.2.2] at H
    have H' : ∑ a∈s.erase i,w a•a=x-w i•i := eq_sub_of_add_eq H
    rw [H']

theorem renorm_diff {x i : E} {t : ℝ} (ht : t<1) : (1/(1-t))•(x-t•i)-x=(t/(1-t))•(x-i) := by
  have H : 1/(1-t)-1=t/(1-t) := by field_simp [show 1-t≠0 by linarith]; ring
  calc
    (1/(1-t))•(x-t•i)-x = (1/(1-t)-1)•x-(1/(1-t)*t)•i := by module
    _ = (t/(1-t))•(x-i) := by rw [H,smul_sub]; congr 2; ring

end BF
