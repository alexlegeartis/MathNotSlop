import Connected
import Table
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset
open scoped BigOperators
namespace StrausWilf

abbrev Tuple (n r:ℕ) := Fin r→Motif n
def used (n r:ℕ)(v:ℕ):Finset (Tuple n r) :=
  univ.filter (fun m=>(allLabels m univ).card=v)

lemma labels_card_le (n r:ℕ)(m:Tuple n r): (allLabels m univ).card≤6*r := by
  calc
    _ ≤ ∑ i:Fin r,(labels (m i)).card := card_biUnion_le
    _ ≤ ∑ _i:Fin r,6 := sum_le_sum (fun i _=>by
      have hh := card_image_le (s:= (univ:Finset (Fin 6))) (f:=m i)
      simpa [labels] using hh)
    _ = _ := by simp [Nat.mul_comm]

lemma slot_mem (n r:ℕ)(m:Tuple n r)(i:Fin r)(p:Fin 6):m i p∈allLabels m univ :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨p,mem_univ _,rfl⟩⟩

/-- Count by number of used labels, with an explicit injection into the
code of all 6r slots and a naming function on v symbols. No enumeration
constant depending on n. -/
theorem used_card (n r v:ℕ) :
    (used n r v).card ≤ v^(6*r)*n^v := by
  classical
  let e (m:↥(used n r v)) : ↥(allLabels m.val univ) ≃ Fin v :=
    (allLabels m.val univ).equivFinOfCardEq ((mem_filter.mp m.property).2)
  let enc (m:↥(used n r v)) : (Fin r→Fin 6→Fin v)×(Fin v→Fin n) :=
    (fun i p=>e m ⟨m.val i p,slot_mem n r m.val i p⟩,fun j=>(e m).symm j |>.val)
  have he : Function.Injective enc := by
    intro m k h
    apply Subtype.ext
    funext i p
    have H1: (enc m).1 i p=(enc k).1 i p:=congrFun (congrFun (congrArg Prod.fst h) i) p
    have H2: (enc m).2=(enc k).2:=congrArg Prod.snd h
    have hdecode (m:↥(used n r v)):(enc m).2 ((enc m).1 i p)=m.val i p:=by
      simp [enc]
    rw [←hdecode m,←hdecode k,H1,H2]
  have h:=Fintype.card_le_of_injective enc he
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  rw [←pow_mul] at h
  simpa only [Fintype.card_fin] using h

/-- Group all tuples by the number of used labels, using an actual
finite partition of the indexing set. -/
lemma sum_used (n r:ℕ)(f:Tuple n r→ℝ):
    (∑ m:Tuple n r,f m)=∑ v∈range (6*r+1),∑ m∈used n r v,f m := by
  classical
  symm
  calc
    _ = ∑ v∈range (6*r+1),∑ m:Tuple n r,
      if (allLabels m univ).card=v then f m else 0 := by
        apply sum_congr rfl
        intro v hv
        simp [used,sum_filter]
    _ = ∑ m:Tuple n r,∑ v∈range (6*r+1),
      if (allLabels m univ).card=v then f m else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      rw [sum_eq_single (allLabels m univ).card]
      · simp
      · intro v hv hne
        simp [Ne.symm hne]
      · intro h
        exfalso
        exact h (mem_range.mpr (by have hh:=labels_card_le n r m; omega))

lemma used_bound_real (n r v:ℕ)(hn:0<n)(hv:v≤6*r) :
    ((used n r v).card:ℝ)≤((6*r:ℕ):ℝ)^(6*r)*(n:ℝ)^v := by
  have H:=used_card n r v
  have hh : v^(6*r)≤(6*r)^(6*r) := Nat.pow_le_pow_left hv _
  exact_mod_cast H.trans (Nat.mul_le_mul_right _ hh)

/-- The n-name count and n^{-max(v-2,0)} probability bound give O(n²),
with a constant depending only on r. -/
theorem weighted_tuple_count (n r:ℕ)(hn:0<n)(f:Tuple n r→ℝ)
    (hf:∀ m,|f m|≤(1/(n:ℝ))^((allLabels m univ).card-2)) :
    |∑ m:Tuple n r,f m| ≤ ((6*r+1:ℕ):ℝ)*((6*r:ℕ):ℝ)^(6*r)*(n:ℝ)^2 := by
  have hnR : 0<(n:ℝ):=by positivity
  have hn1 : 1≤(n:ℝ):=by exact_mod_cast hn
  calc
    _ ≤ ∑ m:Tuple n r,|f m| := abs_sum_le_sum_abs _ _
    _ = ∑ v∈range (6*r+1),∑ m∈used n r v,|f m| := sum_used n r _
    _ ≤ ∑ v∈range (6*r+1),((6*r:ℕ):ℝ)^(6*r)*(n:ℝ)^2 := by
      apply sum_le_sum
      intro v hv
      have hv':v≤6*r:=by have hh:=mem_range.mp hv; omega
      calc
        _ ≤ ∑ _m∈used n r v,(1/(n:ℝ))^(v-2) := by
          apply sum_le_sum
          intro m hm
          have he: (allLabels m univ).card=v:=(mem_filter.mp hm).2
          simpa [he] using hf m
        _ = ((used n r v).card:ℝ)*(1/(n:ℝ))^(v-2) := by simp [nsmul_eq_mul]
        _ ≤ (((6*r:ℕ):ℝ)^(6*r)*(n:ℝ)^v)*(1/(n:ℝ))^(v-2) :=
          mul_le_mul_of_nonneg_right (used_bound_real n r v hn hv') (by positivity)
        _ ≤ _ := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          by_cases h:v≤2
          · rw [Nat.sub_eq_zero_of_le h,pow_zero,mul_one]
            exact pow_le_pow_right₀ hn1 h
          · have he:v=(v-2)+2:=by omega
            rw [show (n:ℝ)^v=(n:ℝ)^(v-2)*(n:ℝ)^2 by rw [←pow_add]; congr 1 <;> omega,one_div,inv_pow]
            rw [mul_comm ((n:ℝ)^(v-2)) ((n:ℝ)^2),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hnR.ne'),mul_one]
    _ = _ := by simp [nsmul_eq_mul]; ring
#print axioms used_card
#print axioms weighted_tuple_count
end StrausWilf
