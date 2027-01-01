import PrimitiveBase
import Mass
import RowBound
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open scoped BigOperators
namespace SP
noncomputable section

lemma AB_eq (L j : ℕ) (hj : j ≤ L) : A L j*B L j=Q L^2 := by
   unfold A B Q
   rw [← pow_add,← pow_mul]
   congr 1; omega
lemma A_half (L j : ℕ) (hj : 0 < j) : A L j/2=2^(4*L+j-1) := by
  unfold A
  rw [show 4*L+j=4*L+j-1+1 by omega,pow_succ,Nat.mul_div_cancel]
  congr 1; omega
lemma B_half (L j : ℕ) (hj : j ≤ L) (hL : 0 < L) : B L j/2=2^(4*L-j-1) := by
  unfold B
  rw [show 4*L-j=4*L-j-1+1 by omega,pow_succ,Nat.mul_div_cancel]
  congr 1; omega
lemma P_mem {L j : ℕ} {v : V} (hv : v∈P L j) :
    A L j/2 < v.1 ∧ v.1 ≤ A L j ∧ B L j/2 < v.2 ∧ v.2 ≤ B L j ∧ Nat.Coprime v.1 v.2 := by
  have H := Finset.mem_filter.mp hv
  have H' := Finset.mem_product.mp H.1
  exact ⟨(Finset.mem_Ioc.mp H'.1).1,(Finset.mem_Ioc.mp H'.1).2,
    (Finset.mem_Ioc.mp H'.2).1,(Finset.mem_Ioc.mp H'.2).2,H.2⟩
lemma P_pos {L j : ℕ} {v : V} (hv : v∈P L j) : positive v := by
  have H := P_mem hv; unfold positive; omega
lemma P_card_upper (L j : ℕ) (hj : j ≤ L) : (P L j).card ≤ Q L^2 := by
  calc
    _ ≤ (R L j).card := Finset.card_filter_le _ _
    _ ≤ A L j*B L j := by
      change ((Finset.Ioc (A L j/2) (A L j)) ×ˢ (Finset.Ioc (B L j/2) (B L j))).card ≤ A L j*B L j
      rw [Finset.card_product,Nat.card_Ioc,Nat.card_Ioc]; gcongr <;> omega
    _ = _ := AB_eq L j hj

lemma primitive_equal {v w : V} (hv : positive v) (hw : positive w)
    (hc : Nat.Coprime v.1 v.2) (hd : Nat.Coprime w.1 w.2)
    (he : v.1*w.2=w.1*v.2) : v=w := by
  have h1 : v.1∣w.1 := hc.dvd_of_dvd_mul_right (by rw [← he]; exact Nat.dvd_mul_right _ _)
  have h2 : w.1∣v.1 := hd.dvd_of_dvd_mul_right (by rw [he]; exact Nat.dvd_mul_right _ _)
  have e1 := Nat.dvd_antisymm h1 h2
  rw [e1] at he
  have e2 : v.2=w.2 := (Nat.eq_of_mul_eq_mul_left hw.1 he).symm
  exact Prod.ext e1 e2

lemma P_disjoint {L i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : i ≠ j) : Disjoint (P L i) (P L j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have hvi := P_mem hv; have hvj := P_mem hw
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hh : A L i ≤ A L j/2 := by
      rw [A_half L j hj]; unfold A
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hh : A L j ≤ A L i/2 := by
      rw [A_half L i hi]; unfold A
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

def pool (L : ℕ) : Finset V := (Finset.Icc 1 L).biUnion (P L)
lemma universe_mem {L : ℕ} {v : V} : v∈pool L ↔ ∃ j∈Finset.Icc 1 L,v∈P L j := Finset.mem_biUnion
lemma universe_valid (L : ℕ) : Valid (pool L) := by
  constructor
  · intro v hv
    obtain ⟨j,hj,hv⟩ := universe_mem.mp hv
    exact P_pos hv
  · intro v hv w hw h
    obtain ⟨i,hi,hv⟩ := universe_mem.mp hv
    obtain ⟨j,hj,hw⟩ := universe_mem.mp hw
    unfold before
    exact lt_or_gt_of_ne (fun he=>h (primitive_equal (P_pos hv) (P_pos hw) (P_mem hv).2.2.2.2 (P_mem hw).2.2.2.2 he))

lemma universe_card (L : ℕ) : (pool L).card=∑ j∈Finset.Icc 1 L,(P L j).card := by
  unfold pool
  rw [Finset.card_biUnion]
  intro i hi j hj h
  exact P_disjoint (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 h

lemma universe_card_lower (L : ℕ) (h : ∀ j∈Finset.Icc 1 L,Q L^2/32 ≤ (P L j).card) :
    L*Q L^2/32 ≤ (pool L).card := by
  rw [universe_card]
  by_cases hL : L=0
  · simp [hL]
  have hdiv : 32∣Q L^2 := by
    unfold Q
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega : 5 ≤ 4*L*2)
  have HH : (∑ _j∈Finset.Icc 1 L,Q L^2/32) ≤ ∑ j∈Finset.Icc 1 L,(P L j).card :=
    Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc] at HH
  have hlen : L+1-1=L := by omega
  rw [hlen] at HH
  obtain ⟨a,ha⟩ := hdiv
  rw [ha, Nat.mul_comm 32 a, Nat.mul_div_cancel _ (by decide : 0<32)] at HH
  rw [ha, Nat.mul_comm 32 a, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0<32)]
  exact HH

lemma mass_le_cost2 {S : Finset V} (h : Valid S) : mass S ≤ cost2 S := by
  rw [mass,cost2_eq h]
  have H := Finset.sum_le_sum (s:=S) (fun v hv=>block_le v (h.1 v hv))
  omega
lemma cost2_mono {S T : Finset V} (h : S⊆T) : cost2 S ≤ cost2 T := by
  unfold cost2
  calc
    _ ≤ ∑ v∈S,∑ w∈T,min (v.1*w.2) (w.1*v.2) :=
      Finset.sum_le_sum (fun v _=>Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _)

lemma block_sum_le (L i j : ℕ) (hi : i ≤ L) (hj : j ≤ L) :
    (∑ v∈P L i,∑ w∈P L j,min (v.1*w.2) (w.1*v.2)) ≤
      Q L^4*SPRow.cell L i j := by
  have H (v : V) (hv : v∈P L i) (w : V) (hw : w∈P L j) :
      min (v.1*w.2) (w.1*v.2) ≤ SPRow.cell L i j := by
    have H₁ := P_mem hv; have H₂ := P_mem hw
    exact min_le_min (Nat.mul_le_mul H₁.2.1 H₂.2.2.2.1)
      (Nat.mul_le_mul H₂.2.1 H₁.2.2.2.1)
  have h := Finset.sum_le_sum (s:=P L i) (fun v hv=>Finset.sum_le_sum (s:=P L j) (fun w hw=>H v hv w hw))
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  calc
    _ ≤ _ := h
    _ ≤ Q L^2*(Q L^2*SPRow.cell L i j) :=
      Nat.mul_le_mul (P_card_upper L i hi) (Nat.mul_le_mul (P_card_upper L j hj) le_rfl)
    _ = _ := by ring

lemma universe_cost (L : ℕ) : cost2 (pool L) ≤ 4*L*Q L^6 := by
  classical
  have Hdis : ∀ i∈Finset.Icc 1 L,∀ j∈Finset.Icc 1 L,i ≠ j→Disjoint (P L i) (P L j) :=
    fun i hi j hj hn=>P_disjoint (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 hn
  unfold cost2 pool
  rw [Finset.sum_biUnion Hdis]
  simp_rw [Finset.sum_biUnion Hdis]
  calc
    _ = ∑ i∈Finset.Icc 1 L,∑ j∈Finset.Icc 1 L,
        ∑ v∈P L i,∑ w∈P L j,min (v.1*w.2) (w.1*v.2) := by
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.sum_comm]
    _ ≤ ∑ i∈Finset.Icc 1 L,∑ j∈Finset.Icc 1 L,Q L^4*SPRow.cell L i j :=
      Finset.sum_le_sum (fun i hi=>Finset.sum_le_sum (fun j hj=>
        block_sum_le L i j (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hj).2))
    _ ≤ ∑ _i∈Finset.Icc 1 L,Q L^4*(3*Q L^2) := by
      apply Finset.sum_le_sum; intro i hi
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (SPRow.row L i (Finset.mem_Icc.mp hi).2)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
      have hlen : L+1-1=L := by omega
      rw [hlen]
      nlinarith [show 0 ≤ L*Q L^6 by positivity]

end
end SP
