import Cumulant

noncomputable section
open Finset
open scoped BigOperators
namespace StrausWilf

lemma partition_disjoint {I:Type*} [Fintype I] [DecidableEq I]
    (P:Finset (Finset I))(hp:IsPartition P):
    ∀ B∈P,∀ C∈P,B≠C→Disjoint B C := by
  intro B hB C hC hne
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨D,hD,huniq⟩:=hp.2 i
  exact hne ((huniq B ⟨hB,hi⟩).trans (huniq C ⟨hC,hj⟩).symm)

lemma partition_cover {I:Type*} [Fintype I] [DecidableEq I]
    (P:Finset (Finset I))(hp:IsPartition P):P.biUnion id=univ := by
  ext i
  simp only [mem_biUnion,id_eq,mem_univ,iff_true]
  exact (hp.2 i).exists

lemma partition_size {I:Type*} [Fintype I] [DecidableEq I]
    (P:Finset (Finset I))(hp:IsPartition P):
    (∑ B∈P,B.card)=Fintype.card I := by
  have hh : (P.biUnion id).card=∑ B∈P,B.card :=
    card_biUnion (s:=P) (t:=id) (fun B hB C hC hne=>partition_disjoint P hp B hB C hC hne)
  rw [partition_cover P hp,card_univ] at hh
  exact hh.symm

lemma block_le_total {I:Type*} [Fintype I] [DecidableEq I]
    (B:Finset I):B.card≤Fintype.card I := by
  simpa using card_le_card (subset_univ B)

def Pairing {I:Type*} (P:Finset (Finset I)):Prop:=∀ B∈P,B.card=2
def gaussianMoment (r:ℕ):ℝ :=
  open Classical in (((partitions (Fin r)).filter Pairing).card:ℝ)

lemma odd_gaussian_zero {r:ℕ}(hr:Odd r):gaussianMoment r=0 := by
  classical
  unfold gaussianMoment
  have h : (partitions (Fin r)).filter Pairing=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨hp,hpair⟩:=mem_filter.mp hP
    have hh:=partition_size P (mem_filter.mp hp).2
    rw [Fintype.card_fin] at hh
    have H : (∑ B∈P,B.card)=2*P.card := by
      calc
        _ = ∑ _B∈P,2 := sum_congr rfl hpair
        _ = _ := by simp [Nat.mul_comm]
    obtain ⟨a,ha⟩:=hr
    omega
  rw [h,card_empty,Nat.cast_zero]

/-- Every partition with blocks of size at least 2 and a nonpair block
has excess at least 1, and if total size is even the excess at least 2.
This is the actual exponent saving, not an assumed moment theorem. -/
lemma nonpair_excess {r:ℕ}(P:Finset (Finset (Fin r)))(hp:IsPartition P)
    (hbig:∀ B∈P,2≤B.card)(hn:¬Pairing P):
    (if Odd r then 1 else 2)≤∑ B∈P,(B.card-2) := by
  classical
  have hsum:=partition_size P hp
  rw [Fintype.card_fin] at hsum
  have hEq : (∑ B∈P,(B.card-2))+2*P.card=r := by
    have hh : (∑ B∈P,(B.card-2))+(∑ _B∈P,2) =∑ B∈P,B.card := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro B hB
      have hb:=hbig B hB
      omega
    simpa [Nat.mul_comm,hsum] using hh
  have hpos:0<∑ B∈P,(B.card-2) := by
    unfold Pairing at hn
    push_neg at hn
    obtain ⟨B,hB,hneq⟩:=hn
    have hh:B.card-2≤∑ T∈P,(T.card-2):=
      single_le_sum (f:=fun T:Finset (Fin r)=>T.card-2) (fun _ _=>Nat.zero_le _) hB
    have hb:=hbig B hB
    omega
  by_cases ho:Odd r
  · rw [if_pos ho]; omega
  · rw [if_neg ho]
    by_contra! h
    have he:∑ B∈P,(B.card-2)=1:=by omega
    exact ho ⟨P.card,by omega⟩

lemma partition_card_le {r:ℕ}(P:Finset (Finset (Fin r)))(hp:IsPartition P):P.card≤r := by
  have hsum:=partition_size P hp
  rw [Fintype.card_fin] at hsum
  calc
    _ = ∑ _B∈P,1 := by simp
    _ ≤ ∑ B∈P,B.card := sum_le_sum (fun B hB=>card_pos.mpr (hp.1 B hB))
    _ = _ := hsum

#print axioms partition_size
#print axioms nonpair_excess
end StrausWilf
