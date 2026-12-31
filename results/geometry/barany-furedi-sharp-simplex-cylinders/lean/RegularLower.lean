import Induction
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]

def RegularGram (s : Finset E) (n : ℕ) : Prop := s.card=n+1 ∧ (∀ i∈s,sq i=1) ∧
  ∀ i∈s,∀ j∈s,i ≠ j → ⟪i,j⟫_ℝ= -(1/(n:ℝ))

-- Exact centered-square gap (idea from IV-1528 support, generalized to finite supports).
theorem weight_gap {t : Finset E} {w : E→ℝ} (ht : t.Nonempty) (hw : ∑ i∈t,w i=1) :
    (∑ i∈t,w i^2)-1/(t.card:ℝ)=∑ i∈t,(w i-1/(t.card:ℝ))^2 := by
  have hm : 0<(t.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib]
  have H : ∑ i∈t,2*w i*(1/(t.card:ℝ))=2*(1/(t.card:ℝ))*∑ i∈t,w i := by
    rw [mul_sum]; apply sum_congr rfl; intro i hi; ring
  rw [H,hw,mul_one,sum_const,nsmul_eq_mul]
  field_simp [hm.ne']
  <;> ring

theorem weight_square_lower {t : Finset E} {w : E→ℝ} (ht : t.Nonempty) (hw : ∑ i∈t,w i=1) :
    1/(t.card:ℝ)≤∑ i∈t,w i^2 := by
  have H := weight_gap ht hw
  linarith [sum_nonneg (fun i (hi:i∈t)=>sq_nonneg (w i-1/(t.card:ℝ)))]

theorem gram_norm {s t : Finset E} {n : ℕ} (hG : RegularGram s n) (ht : t⊆s) {z : E} {w : E→ℝ}
    (hw : Bary t w z) : sq z=(1+1/(n:ℝ))*(∑ i∈t,w i^2)-1/(n:ℝ) := by
  have hI : ∀ i∈t,⟪i,z⟫_ℝ=(1+1/(n:ℝ))*w i-1/(n:ℝ) := by
    intro i hi
    rw [←hw.2.2,inner_sum]
    simp_rw [real_inner_smul_right]
    have he : ∑ j∈t.erase i,w j*⟪i,j⟫_ℝ=-(1/(n:ℝ))*(1-w i) := by
      have H : ∑ j∈t.erase i,w j=1-w i := by
        have HS:=sum_erase_add _ hi (f:=w); rw [hw.2.1] at HS; linarith
      calc
        (∑ j∈t.erase i,w j*⟪i,j⟫_ℝ) = ∑ j∈t.erase i,w j*(-(1/(n:ℝ))) := by
          apply sum_congr rfl; intro j hj
          rw [hG.2.2 i (ht hi) j (ht (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm]
        _ = _ := by rw [←sum_mul,H]; ring
    have H := sum_erase_add _ hi (f:=fun j=>w j*⟪i,j⟫_ℝ)
    rw [←H,he,inner_self_sq,hG.2.1 i (ht hi)]; ring
  have H : sq z=∑ i∈t,w i*⟪i,z⟫_ℝ := by
    calc
      sq z = ⟪z,z⟫_ℝ := (inner_self_sq z).symm
      _ = ⟪∑ i∈t,w i•i,z⟫_ℝ := by rw [hw.2.2]
      _ = ∑ i∈t,w i*⟪i,z⟫_ℝ := by rw [sum_inner]; simp only [real_inner_smul_left]
  rw [H]
  have H' : (∑ i∈t,w i*⟪i,z⟫_ℝ)=∑ i∈t,((1+1/(n:ℝ))*w i^2-(1/(n:ℝ))*w i) := by
    apply sum_congr rfl; intro i hi; rw [hI i hi]; ring
  rw [H',sum_sub_distrib,←mul_sum,←mul_sum,hw.2.1,mul_one]

theorem regular_center {s : Finset E} {n : ℕ} (hn : 0 < n) (hG : RegularGram s n) : (0:E)∈hull s := by
  let w : E→ℝ := fun _=>1/((n:ℝ)+1)
  let z := ∑ i∈s,w i•i
  have hm : 0 < (n:ℝ)+1 := by positivity
  have hw : Bary s w z := by
    refine ⟨fun i hi=>by dsimp [w]; positivity,?_,rfl⟩
    dsimp [w]; rw [sum_const,nsmul_eq_mul,hG.1,Nat.cast_add,Nat.cast_one]
    field_simp [hm.ne']
  have H := gram_norm hG (subset_rfl : s⊆s) hw
  have hs : ∑ i∈s,w i^2=1/((n:ℝ)+1) := by
    dsimp [w]; rw [sum_const,nsmul_eq_mul,hG.1,Nat.cast_add,Nat.cast_one]; field_simp [hm.ne']
  rw [hs] at H
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have H' : sq z=0 := by field_simp [hm.ne',hnr.ne'] at H; nlinarith
  exact (sq_eq_zero.mp H') ▸ mem_hull_iff.mpr ⟨w,hw⟩

theorem regular_lower {s : Finset E} {n k : ℕ} (hn : 0 < n) (hk : k≤n) (hG : RegularGram s n)
    {z : E} (hz : Sparse s k z) : A n k≤sq z := by
  obtain ⟨t,ht,htc,hzt⟩:=hz
  obtain ⟨w,hw⟩:=mem_hull_iff.mp hzt
  have htn := hull_nonempty_finset hzt
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have htr : 0<(t.card:ℝ) := by exact_mod_cast card_pos.mpr htn
  have htc' : (t.card:ℝ)≤(k:ℝ)+1 := by exact_mod_cast htc
  have H := weight_square_lower htn hw.2.1
  have H' : 1/((k:ℝ)+1)≤1/(t.card:ℝ) := one_div_le_one_div_of_le htr htc'
  rw [gram_norm hG ht hw]
  have hh : A n k=(1+1/(n:ℝ))*(1/((k:ℝ)+1))-1/(n:ℝ) := by
    unfold A; field_simp [hnr.ne',show (k:ℝ)+1≠0 by positivity]; ring
  rw [hh]
  linarith [mul_le_mul_of_nonneg_left (le_trans H' H) (show 0≤1+1/(n:ℝ) by positivity)]

theorem regular_achieves {s : Finset E} {n k : ℕ} (hn : 0 < n) (hk : k≤n) (hG : RegularGram s n) :
    ∃ z, Sparse s k z ∧ sq z=A n k := by
  obtain ⟨z,hz,hbound⟩:=pointwise (E:=E) n s hG.1 k hk 0 (regular_center hn hG) 1 (fun i hi=>(hG.2.1 i hi).le)
  simp [sq_neg,sq] at hbound ⊢
  exact ⟨z,hz,le_antisymm hbound (regular_lower hn hk hG hz)⟩

end BF
