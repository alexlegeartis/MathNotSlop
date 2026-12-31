import Select
import Coeff
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]

def Sparse (s : Finset E) (k : ℕ) (z : E) : Prop := ∃ t : Finset E,t⊆s ∧ t.card≤k+1 ∧ z∈hull t

theorem sparse_mono {s t : Finset E} {k : ℕ} {z : E} (h : s⊆t) : Sparse s k z → Sparse t k z := by
  rintro ⟨u,hu,hc,hz⟩; exact ⟨u,hu.trans h,hc,hz⟩

theorem sparse_mem {s : Finset E} {k : ℕ} {z : E} : Sparse s k z → z∈hull s := by
  rintro ⟨t,ht,_,hz⟩; exact hull_mono ht hz

def Claim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) : Prop :=
    ∀ (s : Finset E),s.card=n+1 → ∀ k≤n,∀ x∈hull s,∀ R:ℝ,(∀ i∈s,sq i≤R) →
      ∃ z, Sparse s k z ∧ sq (x-z)≤A n k*(R-sq x)

-- Given any facet projection, descend from its positive support. The
-- induction hypothesis is invoked solely in a strictly smaller cardinality.
theorem descend {n k : ℕ} (hk : 0 < k) (hkn : k < n) (IH : ∀ m < n,Claim E m)
    {s : Finset E} (hcard : s.card=n+1) {i : E} (hi : i∈s) {x q : E} (hq : Nearest (s.erase i) x q)
    {R : ℝ} (hR : ∀ v∈s,sq v≤R) : ∃ z,Sparse s k z ∧ sq (x-z)≤cost x q R (A (n-1) k) := by
  obtain ⟨w,hw⟩:=mem_hull_iff.mp hq.1
  let t := supp (s.erase i) w
  have htS : t⊆s.erase i := supp_subset ..
  have htS' : t⊆s := htS.trans (erase_subset ..)
  have hqT : q∈hull t := mem_hull_iff.mpr ⟨w,bary_supp hw⟩
  have htR : ∀ v∈t,sq v≤R := fun v hv=>hR v (htS' hv)
  have htC : t.card≤n := by have H := Finset.card_le_card htS; rw [card_erase_of_mem hi,hcard] at H; omega
  have hc : 0≤A (n-1) k := A_nonneg (by omega)
  have hr := residual_nonneg hqT htR
  by_cases H : t.card≤k+1
  · refine ⟨q,⟨t,htS',H,hqT⟩,?_⟩
    unfold cost; exact le_add_of_nonneg_right (mul_nonneg hc hr)
  · let m := t.card-1
    have hm : m < n := by omega
    have hmk : k≤m := by omega
    have hm0 : 0<m := by omega
    have htc : t.card=m+1 := by omega
    obtain ⟨z,hz,hbound⟩ := IH m hm t htc k hmk q hqT R htR
    have H1 := A_mono hm0 (show m≤n-1 by omega) hmk
    refine ⟨z,sparse_mono htS' hz,?_⟩
    have hzT : z∈hull (supp (s.erase i) w) := sparse_mem hz
    rw [pythagoras_support hq hw hzT]
    unfold cost
    have HH := le_trans hbound (mul_le_mul_of_nonneg_right H1 hr)
    linarith

theorem pointwise : ∀ n : ℕ,Claim E n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    intro s hcard k hk x hx R hR
    have hres := residual_nonneg hx hR
    by_cases hkn : k=n
    · subst k
      refine ⟨x,⟨s,subset_rfl,hcard.le,hx⟩,?_⟩
      rw [sub_self,A_diag,zero_mul]; simp [sq]
    have hkn' : k < n := by omega
    by_cases hk0 : k=0
    · subst k
      obtain ⟨i,hi,hi'⟩:=vertex_exists hx hR
      have hs : ({i}:Finset E)⊆s := singleton_subset_iff.mpr hi
      refine ⟨i,⟨{i},hs,by simp,vertex_hull (mem_singleton_self _)⟩,?_⟩
      rw [A_zero_right n (by omega),one_mul]; exact hi'
    have hkpos : 0 < k := by omega
    have hc : 0≤A (n-1) k := A_nonneg (by omega)
    have hc1 : A (n-1) k<1 := A_lt_one (by omega) hkpos (by omega)
    by_cases hfac : ∃ i∈s,x∈hull (s.erase i)
    · obtain ⟨i,hi,hx'⟩:=hfac
      have hCard : (s.erase i).card=n-1+1 := by rw [card_erase_of_mem hi,hcard]; omega
      obtain ⟨z,hz,hzb⟩:=IH (n-1) (by omega) (s.erase i) hCard k (by omega) x hx' R (fun v hv=>hR v (mem_of_mem_erase hv))
      exact ⟨z,sparse_mono (erase_subset ..) hz,le_trans hzb (mul_le_mul_of_nonneg_right (A_strict_step hkpos hkn').le hres)⟩
    obtain ⟨w,hw⟩:=mem_hull_iff.mp hx
    have hp : ∀ i∈s,0<w i := fun i hi=>lt_of_le_of_ne (hw.1 i hi) (fun h=>hfac ⟨i,hi,erase_bary hw hi h.symm⟩)
    obtain ⟨i,hi,q,hq,hcost,_⟩:=select_facet hw hp (by omega) hR hc hc1
    obtain ⟨z,hz,hzb⟩:=descend hkpos hkn' IH hcard hi hq hR
    have hcoef : A (n-1) k+(1-A (n-1) k)/((s.card:ℝ)-1)^2=A n k := by
      rw [hcard,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,A_step hkpos hkn']
    rw [hcoef] at hcost
    exact ⟨z,hz,le_trans hzb hcost⟩

theorem strict_boundary {s : Finset E} {n k : ℕ} (hcard : s.card=n+1) (hk : 0 < k) (hkn : k < n)
    {i : E} (hi : i∈s) {x : E} (hx : x∈hull (s.erase i)) {R : ℝ} (hR : ∀ v∈s,sq v≤R)
    (hr : 0 < R-sq x) : ∃ z,Sparse s k z ∧ sq (x-z)<A n k*(R-sq x) := by
  have hCard : (s.erase i).card=n-1+1 := by rw [card_erase_of_mem hi,hcard]; omega
  obtain ⟨z,hz,hzb⟩:=pointwise (E:=E) (n-1) (s.erase i) hCard k (by omega) x hx R (fun v hv=>hR v (mem_of_mem_erase hv))
  exact ⟨z,sparse_mono (erase_subset ..) hz,lt_of_le_of_lt hzb (mul_lt_mul_of_pos_right (A_strict_step hk hkn) hr)⟩

theorem strict_radial {s : Finset E} {n k : ℕ} (hcard : s.card=n+1) (hk : 0 < k) (hkn : k < n-1)
    {x : E} (hx : x∈hull s) {R : ℝ} (hR : ∀ v∈s,sq v≤R) (hr : 0 < R-sq x) (hRad : radial s x ≠ 0) :
    ∃ z,Sparse s k z ∧ sq (x-z)<A n k*(R-sq x) := by
  by_cases H : ∃ i∈s,x∈hull (s.erase i)
  · obtain ⟨i,hi,hxi⟩:=H; exact strict_boundary hcard hk (by omega) hi hxi hR hr
  obtain ⟨w,hw⟩:=mem_hull_iff.mp hx
  have hp : ∀ i∈s,0<w i := fun i hi=>lt_of_le_of_ne (hw.1 i hi) (fun h=>H ⟨i,hi,erase_bary hw hi h.symm⟩)
  have hc := A_pos hkn
  have hc1 : A (n-1) k<1 := A_lt_one (by omega) hk (by omega)
  obtain ⟨i,hi,q,hq,_,hcost⟩:=select_facet hw hp (by omega) hR hc.le hc1
  obtain ⟨z,hz,hzb⟩:=descend hk (by omega) (fun m _=>pointwise (E:=E) m) hcard hi hq hR
  have hcoef : A (n-1) k+(1-A (n-1) k)/((s.card:ℝ)-1)^2=A n k := by
    rw [hcard,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,A_step hk (by omega)]
  rw [hcoef] at hcost
  exact ⟨z,hz,lt_of_le_of_lt hzb (hcost hc hRad hr)⟩

end BF
