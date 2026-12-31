import Cylinder
import FacetEquality
import RegularLower
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]

theorem dir_full {s : Finset E} {x : E} (hx : x∈hull s) (hfull : affineSpan ℝ (s:Set E)=⊤) : dir s x=⊤ := by
  rw [dir_eq_vectorSpan hx]
  exact AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E hfull

theorem facet_regular {s : Finset E} {n : ℕ} (hn : 0<n) (hcard : s.card=n+1)
    {x : E} (hx : x∈hull s) (hfull : affineSpan ℝ (s:Set E)=⊤)
    (hR : ∀ i∈s,sq i≤1) (hr : 0<1-sq x)
    (hLow : ∀ i∈s,∀ y∈hull (s.erase i),(1-sq x)/(n:ℝ)^2≤sq (x-y)) : x=0 ∧ RegularGram s n := by
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hm : 0<(n:ℝ)+1 := by positivity
  have hLow' : ∀ i∈s,∀ y∈hull (s.erase i),(1-sq x)/((s.card:ℝ)-1)^2≤sq (x-y) := by
    rw [hcard,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]; exact hLow
  obtain ⟨w,hw,hweights,hsphere,hrad,hnrms⟩:=facet_equality_data hx (by omega) hR hr hLow'
  have horth : ∀ i∈s,⟪x,i-x⟫_ℝ=0 := by
    intro i hi
    have H := hrad i hi
    rw [sq_sub,hsphere i hi,←real_inner_comm i x] at H
    rw [inner_sub_right,inner_self_sq]; linarith
  have hxd : x∈dir s x := by rw [dir_full hx hfull]; trivial
  obtain ⟨u,hu⟩:=(Submodule.mem_span_image_finset_iff_exists_fun' ℝ (v:=fun i:E=>i-x) (s:=s)).mp hxd
  have hzero : x=0 := by
    apply sq_eq_zero.mp
    calc
      sq x = ⟪x,x⟫_ℝ := (inner_self_sq _).symm
      _ = ⟪x,∑ i∈s,u i•(i-x)⟫_ℝ := by rw [hu]
      _ = 0 := by rw [inner_sum]; apply sum_eq_zero; intro i hi; rw [real_inner_smul_right,horth i hi,mul_zero]
  refine ⟨hzero,hcard,hsphere,?_⟩
  intro i hi j hj hij
  have hwi : w i=1/((n:ℝ)+1) := by rw [hweights i hi,hcard,Nat.cast_add,Nat.cast_one]
  have hwlt : w i<1 := by rw [hwi]; exact (div_lt_iff₀ hm).2 (by linarith)
  let q := renorm x i (w i)
  have hq : Nearest (s.erase i) x q := hnrms i hi
  have hw' : ∀ j∈s.erase i,0< (1/(1-w i))*w j := by
    intro j hj; apply mul_pos (one_div_pos.mpr (sub_pos.mpr hwlt)); rw [hweights j (mem_of_mem_erase hj),hcard,Nat.cast_add,Nat.cast_one]; positivity
  let v : E→ℝ := fun j=>(1/(1-w i))*w j
  have hv : Bary (s.erase i) v q := by
    refine ⟨fun j hj=>(hw' j hj).le,?_,?_⟩
    · have H := sum_erase_add _ hi (f:=w); rw [hw.2.1] at H
      have H' : ∑ a∈s.erase i,w a=1-w i := by linarith
      dsimp [v]; rw [←mul_sum,H']; field_simp [show 1-w i≠0 by linarith]
    · dsimp [v,q,renorm]; simp only [mul_smul,←smul_sum]
      have H := sum_erase_add _ hi (f:=fun a=>w a•a); rw [hw.2.2] at H
      rw [eq_sub_of_add_eq H]
  have hJ : j∈s.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  have hJ' : j∈supp (s.erase i) v := mem_filter.mpr ⟨hJ,hw' j hJ⟩
  have Ho := nearest_support_inner hq hv j hJ'
  have hqeq : q=(-(1/(n:ℝ)))•i := by
    have he : (1/(1-1/((n:ℝ)+1)))*(1/((n:ℝ)+1))=1/(n:ℝ) := by
      have hd : 1-1/((n:ℝ)+1) ≠ 0 := by
        have H : 1/((n:ℝ)+1)<1 := (div_lt_iff₀ hm).2 (by linarith)
        linarith
      field_simp [hnr.ne',hm.ne',hd] <;> ring
    change (1/(1-w i))•(x-w i•i)= _
    rw [hzero,hwi,zero_sub,smul_neg,←mul_smul,he,neg_smul]
  rw [hzero,hqeq,zero_sub,neg_smul,neg_neg,sub_neg_eq_add,real_inner_smul_left,inner_add_right,real_inner_smul_right,inner_self_sq,hsphere i hi] at Ho
  have hpos : 0<1/(n:ℝ) := one_div_pos.mpr hnr
  have H := (mul_eq_zero.mp Ho).resolve_left hpos.ne'
  linarith

theorem rigidity {s : Finset E} {n k : ℕ} (hcard : s.card=n+1) (hk : 0<k) (hkn : k<n)
    {x : E} (hx : x∈hull s) (hfull : affineSpan ℝ (s:Set E)=⊤)
    (hR : ∀ i∈s,sq i≤1) (hr : 0<1-sq x)
    (hLow : ∀ z,Sparse s k z → A n k*(1-sq x)≤sq (x-z)) : x=0 ∧ RegularGram s n := by
  have hn : 0<n := by omega
  by_cases htop : k=n-1
  · apply facet_regular hn hcard hx hfull hR hr
    intro i hi y hy
    have hc : (s.erase i).card≤k+1 := by rw [card_erase_of_mem hi,hcard]; omega
    have H := hLow y ⟨s.erase i,erase_subset ..,hc,hy⟩
    rw [htop,A_top_face hn] at H
    simpa [div_eq_mul_inv,mul_comm] using H
  have hmid : k<n-1 := by omega
  have hrad : radial s x=x := by
    unfold radial; apply Submodule.starProjection_eq_self_iff.mpr; rw [dir_full hx hfull]; trivial
  have hz : x=0 := by
    by_contra! hne
    obtain ⟨z,hzs,H⟩:=strict_radial hcard hk hmid hx hR hr (by rw [hrad]; exact hne)
    exact (not_lt_of_ge (hLow z hzs)) H
  apply facet_regular hn hcard hx hfull hR hr
  intro i hi y hy
  have hne : (s.erase i).Nonempty := hull_nonempty_finset hy
  obtain ⟨q,hq⟩:=nearest_exists hne x
  obtain ⟨z,hzs,H⟩:=descend hk hkn (fun m _=>pointwise (E:=E) m) hcard hi hq hR
  have ck := A_lt_one (show 0<n-1 by omega) hk (show k≤n-1 by omega)
  have Hlow := hLow z hzs
  have Hcoeff := A_step hk hkn
  have Hq := le_trans Hlow H
  rw [hz] at Hq
  unfold cost at Hq
  simp only [zero_sub,sq_neg,show sq (0:E)=0 by simp [sq],sub_zero,mul_one] at Hq
  have Hq' : 1/(n:ℝ)^2≤sq q := by
    have hc : 0<1-A (n-1) k := sub_pos.mpr ck
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [div_eq_mul_inv] at Hcoeff
    simp only [one_div,div_eq_mul_inv] at *
    nlinarith [Hcoeff,Hq]
  rw [hz,zero_sub,sq_neg,show sq (0:E)=0 by simp [sq],sub_zero]
  have Hqy := hq.2 y hy
  rw [hz,zero_sub,zero_sub,sq_neg,sq_neg] at Hqy
  exact le_trans Hq' Hqy

theorem equality_iff {s : Finset E} {n k : ℕ} (hcard : s.card=n+1) (hk : 0<k) (hkn : k<n)
    {x : E} (hx : x∈hull s) (hfull : affineSpan ℝ (s:Set E)=⊤)
    (hR : ∀ i∈s,sq i≤1) (hr : 0<1-sq x) :
    (∀ z,Sparse s k z → A n k*(1-sq x)≤sq (x-z)) ↔ x=0 ∧ RegularGram s n := by
  constructor
  · exact rigidity hcard hk hkn hx hfull hR hr
  · rintro ⟨rfl,hG⟩ z hz
    simpa [sq_neg,sq] using regular_lower (show 0<n by omega) hkn.le hG hz
end BF
