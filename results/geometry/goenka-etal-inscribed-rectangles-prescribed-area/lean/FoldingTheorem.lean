import Maximum
import Similarity
import FoldNormalized
open Set MeasureTheory
open scoped Pointwise
namespace PrescribedRectangle
noncomputable section

-- Main original theorem, with the classical planar Brunn--Minkowski dependency explicitly typed.
theorem prescribed_rectangle (bm : BrunnMinkowski2) {K : Set Plane}
    (hK : ConvexBody K) {R : ℝ} (hR : 0<R) (hr : R≤area K/2) : Rectangle K R :=
  arbitrary_prescribed_from_strict (fun _ hk hs _ hp hlt=>strict_prescribed_rectangle bm hk hs hp hlt) hK hR hr

-- Goenka--Moore--Sun--White, Pacific J. Math. 341 (2026), Lemma 3.6,
-- itself valid without central symmetry: one of the four exterior caps.
def PublishedCapLemma : Prop :=
  ∀ (K : Set Plane) (p u v : Plane),ConvexBody K → area K=1 →
    p∈frontier K → p+u∈frontier K → p+v∈frontier K → p+u+v∈frontier K →
    dot u v=0 →
    let r := len u * len v
    0<r → r≤1/2 →
    let B := (Real.sqrt (1-2*r)+1-r)/4
    (B≤area (exteriorCap K p (-v)) ∨
      B≤area (exteriorCap K (p+v) v) ∨
      B≤area (exteriorCap K p (-u)) ∨
      B≤area (exteriorCap K (p+u) u))

theorem len_neg (x : Plane) : len (-x)=len x := by unfold len; simp

theorem dot_comm (x y : Plane) : dot x y=dot y x := by unfold dot; ring

theorem dot_neg_right (x y : Plane) : dot x (-y)= -dot x y := by unfold dot; simp; ring

theorem dot_smul_right (x y : Plane) (a : ℝ) : dot x (a • y)=a*dot x y := by
  unfold dot
  simp
  ring

theorem exteriorCap_scale_normal (K : Set Plane) (p n : Plane) {a : ℝ} (ha : 0<a) :
    exteriorCap K p (a • n)=exteriorCap K p n := by
  ext x
  change (x∈K ∧ 0≤dot (x-p) (a • n))↔(x∈K ∧ 0≤dot (x-p) n)
  rw [dot_smul_right,mul_nonneg_iff_of_pos_left ha]

theorem exteriorCap_shift (K : Set Plane) (p u n : Plane) (hd : dot u n=0) :
    exteriorCap K (p+u) n=exteriorCap K p n := by
  ext x
  have he : dot (x-(p+u)) n=dot (x-p) n := by
    unfold dot at hd ⊢
    simp
    linarith
  change (x∈K ∧ 0≤dot (x-(p+u)) n)↔ (x∈K ∧ 0≤dot (x-p) n)
  rw [he]

-- Relabeling the chosen side; the published lemma is used only for the numerical cap estimate.
theorem choose_cap (cap : PublishedCapLemma) {K : Set Plane} (hK : ConvexBody K) (hA : area K=1)
    (hrect : Rectangle K (4/9)) :
    ∃ p u v : Plane,p∈frontier K ∧ p+u∈frontier K ∧ p+v∈frontier K ∧ p+u+v∈frontier K ∧
      dot u v=0 ∧ len u*len v=4/9 ∧ 2/9≤area (exteriorCap K p (-v)) := by
  obtain ⟨p,u,v,hp,hu,hv,huv,hd,ha,_⟩ := hrect
  have hc := cap K p u v hK hA hp hu hv huv hd
  dsimp at hc
  have h := hc (by rw [ha]; norm_num) (by rw [ha]; norm_num)
  rw [ha] at h
  have he : (Real.sqrt (1-2*(4/9:ℝ))+1-4/9)/4=2/9 := by
    have hs : Real.sqrt (1-2*(4/9:ℝ))=1/3 := by
      rw [show 1-2*(4/9:ℝ)=(1/3)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤1/3)]
    rw [hs]; norm_num
  rw [he] at h
  rcases h with h|h|h|h
  · exact ⟨p,u,v,hp,hu,hv,huv,hd,ha,h⟩
  · refine ⟨p+v,u,-v,hv,?_,?_,?_,?_,?_,?_⟩
    · simpa [add_assoc,add_comm,add_left_comm] using huv
    · simpa using hp
    · simpa [add_assoc,add_comm,add_left_comm] using hu
    · rw [dot_neg_right,hd,neg_zero]
    · rw [len_neg,ha]
    · simpa using h
  · refine ⟨p,v,u,hp,hv,hu,?_,?_,?_,h⟩
    · simpa [add_assoc,add_comm,add_left_comm] using huv
    · rwa [dot_comm]
    · rwa [mul_comm]
  · refine ⟨p+u,v,-u,hu,huv,?_,?_,?_,?_,?_⟩
    · simpa using hp
    · simpa [add_assoc,add_comm,add_left_comm] using hv
    · rw [dot_neg_right,dot_comm v u,hd,neg_zero]
    · rw [len_neg,mul_comm,ha]
    · simpa using h

-- A normalized rectangle and its actual cap yield a physical fold.
theorem fold_axis_frame {K : Set Plane} (hK : ConvexBody K) (hA : area K=1)
    {w h c s : ℝ} (hw : 0<w) (hh : 0<h) (wh : w*h=4/9)
    (hc : c^2+s^2=1) (b : Plane)
    (h00 : sim 1 c s b (0,0)∈frontier K) (hw0 : sim 1 c s b (w,0)∈frontier K)
    (h0h : sim 1 c s b (0,-h)∈frontier K) (hwh : sim 1 c s b (w,-h)∈frontier K)
    (hbig : 2/9≤area (exteriorCap K b (rot c s (0,1)))) : FoldingAtLeast K (4/9) := by
  have ht : (0:ℝ)<1 := by norm_num
  let L := sim 1 c s b ⁻¹' K
  have hL : ConvexBody L := sim_body hK ht hc b
  have hAL : area L=1 := by rw [sim_area ht hc b K,hA]; norm_num
  have h0 := (sim_frontier ht hc b K (0,0)).mpr h00
  have hw' := (sim_frontier ht hc b K (w,0)).mpr hw0
  have h0' := (sim_frontier ht hc b K (0,-h)).mpr h0h
  have hh' := (sim_frontier ht hc b K (w,-h)).mpr hwh
  have fmem {x : Plane} (hx : x∈frontier L) : x∈L := by
    have hh := frontier_subset_closure hx
    rwa [hL.1.isClosed.closure_eq] at hh
  have he := sim_cap_preimage ht hc b 0 K
  have hs : sim 1 c s b (0,0)=b := by simp [sim,rot]
  rw [hs] at he
  have hharea := sim_area ht hc b (exteriorCap K b (rot c s (0,1)))
  rw [he] at hharea
  norm_num at hharea
  have hbig' : 2/9≤area (topCap L 0) := by rw [hharea]; exact hbig
  obtain ⟨t,ht',hf⟩ := normalized_fold_exists hL hw hh wh h0 hw' (fmem h0') (fmem hh') hbig'
  apply transport_horizontal_fold ht hc b K (4/9) t _ hf
  change (4/9:ℝ)*area L/2≤area (topCap L t)
  rw [hAL]
  linarith

theorem fold_chosen_cap {K : Set Plane} (hK : ConvexBody K) (hA : area K=1)
    {p u v : Plane} (hp : p∈frontier K) (hu : p+u∈frontier K)
    (hv : p+v∈frontier K) (huv : p+u+v∈frontier K)
    (hd : dot u v=0) (ha : len u*len v=4/9)
    (big : 2/9≤area (exteriorCap K p (-v))) : FoldingAtLeast K (4/9) := by
  let h := len v
  let w := len u
  have hh : 0<h := by
    have h1 := len_nonneg v
    by_contra! h2
    have he : len v=0 := le_antisymm h2 h1
    rw [he,mul_zero] at ha
    norm_num at ha
  have hw : 0<w := by
    have h1 := len_nonneg u
    by_contra! h2
    have he : len u=0 := le_antisymm h2 h1
    rw [he,zero_mul] at ha
    norm_num at ha
  let c := -v.2/h
  let s := v.1/h
  have hc : c^2+s^2=1 := by
    dsimp [c,s,h]
    have hn : len v≠0 := hh.ne'
    have hsq := len_sq v
    unfold sqLen at hsq
    field_simp [hn]
    linarith
  have hvrot : rot c s (0,-h)=v := by
    apply Prod.ext <;> simp [rot,c,s,hh.ne']
  have hn : h • rot c s (0,1)= -v := by
    rw [←hvrot]
    apply Prod.ext <;> simp [rot] <;> ring
  have hcap : exteriorCap K p (rot c s (0,1))=exteriorCap K p (-v) := by
    rw [←hn,exteriorCap_scale_normal K p _ hh]
  let q := rot c (-s) u
  have hci : c^2+(-s)^2=1 := by nlinarith
  have hq : rot c s q=u := by simpa [q] using rot_inv hci u
  have hqd : dot q (0,-h)=0 := by
    rw [←rot_dot hc q (0,-h),hq,hvrot,hd]
  have hqy : q.2=0 := by
    unfold dot at hqd
    simp only [mul_zero,zero_add] at hqd
    change q.2*(-h)=0 at hqd
    exact (mul_eq_zero.mp hqd).resolve_right (neg_ne_zero.mpr hh.ne')
  have hqW : len q=w := rot_len hci u
  let a := q.1
  have hqa : q=(a,0) := Prod.ext rfl hqy
  have hwabs : w=|a| := by
    rw [←hqW,hqa]
    simp [len,Real.sqrt_sq_eq_abs]
  by_cases hap : 0≤a
  · have he : a=w := by rwa [abs_of_nonneg hap,eq_comm] at hwabs
    have hwu : rot c s (w,0)=u := by rw [←he,←hqa,hq]
    have h00 : sim 1 c s p (0,0)=p := by simp [sim,rot]
    have hw0 : sim 1 c s p (w,0)=p+u := by simp [sim,hwu,add_comm]
    have h0h : sim 1 c s p (0,-h)=p+v := by simp [sim,hvrot,add_comm]
    have hwh : sim 1 c s p (w,-h)=p+u+v := by
      have hs : ((w,-h):Plane)=(w,0)+(0,-h) := by apply Prod.ext <;> simp
      rw [sim,hs,rot_add,hwu,hvrot,one_smul]
      abel
    exact fold_axis_frame hK hA hw hh ha hc p (by rwa [h00]) (by rwa [hw0]) (by rwa [h0h]) (by rwa [hwh])
      (by rw [hcap]; exact big)
  · have he : a= -w := by rw [abs_of_neg (lt_of_not_ge hap)] at hwabs; linarith
    have hwu : rot c s (w,0)= -u := by
      rw [←hq, hqa,he]
      apply Prod.ext <;> simp [rot] <;> ring
    let b := p+u
    have h00 : sim 1 c s b (0,0)=p+u := by simp [sim,rot,b]
    have hw0 : sim 1 c s b (w,0)=p := by simp [sim,hwu,b,add_assoc,add_left_comm,add_comm]
    have h0h : sim 1 c s b (0,-h)=p+u+v := by simp [sim,hvrot,b,add_assoc,add_left_comm,add_comm]
    have hwh : sim 1 c s b (w,-h)=p+v := by
      have hs : ((w,-h):Plane)=(w,0)+(0,-h) := by apply Prod.ext <;> simp
      rw [sim,hs,rot_add,hwu,hvrot,one_smul]
      unfold b
      abel
    have hcapb : exteriorCap K b (rot c s (0,1))=exteriorCap K p (-v) := by
      rw [show exteriorCap K b (rot c s (0,1))=exteriorCap K b (-v) by rw [←hn,exteriorCap_scale_normal K b _ hh]]
      exact exteriorCap_shift K p u (-v) (by rw [dot_neg_right,hd,neg_zero])
    exact fold_axis_frame hK hA hw hh ha hc b (by rwa [h00]) (by rwa [hw0]) (by rwa [h0h]) (by rwa [hwh])
      (by rw [hcapb]; exact big)

theorem folding_unit (bm : BrunnMinkowski2) (cap : PublishedCapLemma) {K : Set Plane}
    (hK : ConvexBody K) (hA : area K=1) : FoldingAtLeast K (4/9) := by
  have hrect := prescribed_rectangle bm hK (show 0<(4/9:ℝ) by norm_num) (by rw [hA]; norm_num)
  obtain ⟨p,u,v,hp,hu,hv,huv,hd,ha,hbig⟩ := choose_cap cap hK hA hrect
  exact fold_chosen_cap hK hA hp hu hv huv hd ha hbig

theorem folding_four_ninths (bm : BrunnMinkowski2) (cap : PublishedCapLemma) {K : Set Plane}
    (hK : ConvexBody K) : FoldingAtLeast K (4/9) := by
  have hA := body_area_pos hK
  let t := (Real.sqrt (area K))⁻¹
  have ht : 0<t := inv_pos.mpr (Real.sqrt_pos.mpr hA)
  have he : area (t • K)=1 := by
    rw [area_smul t ht.le]
    dsimp [t]
    rw [inv_pow,Real.sq_sqrt hA.le,inv_mul_cancel₀ hA.ne']
  exact scale_folding_back ht (folding_unit bm cap (scale_body hK ht) he)

#print axioms prescribed_rectangle
#print axioms folding_four_ninths
end
end PrescribedRectangle
