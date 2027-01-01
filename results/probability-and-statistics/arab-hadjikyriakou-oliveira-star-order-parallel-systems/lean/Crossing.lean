import CrossApprox
import Subsystem
import Mathlib.Algebra.BigOperators.Fin
open Finset StarEndpoint
open scoped BigOperators
namespace ExpStar
noncomputable section

/-- The target cumulative ratios equal 2 or 1/2, with initial ratio 1. -/
def targetU (sig:ℕ→Bool) (j:ℕ) : ℝ := if j=0 then 1 else if sig (j-1) then 2 else 1/2

def ratioN (sig:ℕ→Bool) (i:ℕ) : ℕ :=
  if i=0 then if sig 0 then 16 else 4
  else if sig i then if sig (i-1) then 8 else 32
  else if sig (i-1) then 2 else 8

lemma targetU_pos (sig:ℕ→Bool) (i:ℕ) : 0<targetU sig i := by unfold targetU; split_ifs <;> norm_num
lemma targetU_zero (sig:ℕ→Bool) : targetU sig 0=1 := by simp [targetU]
lemma targetU_succ (sig:ℕ→Bool) (i:ℕ) : targetU sig (i+1)=if sig i then 2 else 1/2 := by simp [targetU]
lemma ratioN_bounds (sig:ℕ→Bool) (i:ℕ) : 2≤(ratioN sig i:ℝ) ∧ (ratioN sig i:ℝ)≤32 := by
  unfold ratioN; split_ifs <;> norm_num
lemma ratioN_identity (sig:ℕ→Bool) (i:ℕ) : (ratioN sig i:ℝ)/8=targetU sig (i+1)/targetU sig i := by
  cases i with
  | zero => cases h:sig 0 <;> norm_num [ratioN,targetU,h]
  | succ i => cases h:sig i <;> cases h':sig (i+1) <;> norm_num [ratioN,targetU,h,h',Nat.succ_eq_add_one]
lemma target_product (sig:ℕ→Bool) (j:ℕ) :
    ∏ i∈range (j+1),(ratioN sig i:ℝ)/8=targetU sig (j+1) := by
  simp_rw [ratioN_identity]
  exact telescope (targetU sig) (targetU_pos sig) (targetU_zero sig) (j+1)

lemma prefix_product (sig:ℕ→Bool) {k j:ℕ} (hj:j<k) :
    (∏ i:Fin (k+1),if i.val≤j then (ratioN sig i.val:ℝ)/8 else 1)=targetU sig (j+1) := by
  change (∏ i:Fin (k+1),(fun z:ℕ=>if z≤j then (ratioN sig z:ℝ)/8 else 1) i.val)=_
  calc
    _ = ∏ i∈range (k+1), (if i≤j then (ratioN sig i:ℝ)/8 else 1) := Fin.prod_univ_eq_prod_range (fun i:ℕ=>if i≤j then (ratioN sig i:ℝ)/8 else 1) (k+1)
    _ = ∏ i∈range (j+1),(ratioN sig i:ℝ)/8 := (Finset.prod_subset_one_on_sdiff (Finset.range_subset_range.mpr (by omega))
      (fun i hi=>by
        have H:=Finset.mem_sdiff.mp hi
        have hn:¬i≤j:=fun h=>H.2 (Finset.mem_range.mpr (by omega))
        rw [if_neg hn])
      (fun i hi=>by rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))])).symm
    _ = _ :=target_product sig j

/-- Exact ratio of ideal products at each low/high split of the grid. -/
theorem ideal_ratio_grid {k j:ℕ} (T:ℝ) (sig:ℕ→Bool) (hj:j<k) :
    idealProd (lamR k T (fun i=>(ratioN sig i:ℝ))) (timeR T j) j =
      targetU sig (j+1)*idealProd (fun i=>8*thetaR k T i) (timeR T j) j := by
  have he:∀ i:Fin (k+1),idealFactor (lamR k T (fun i=>(ratioN sig i:ℝ))) (timeR T j) j i=
      (if i.val≤j then (ratioN sig i.val:ℝ)/8 else 1)*idealFactor (fun i=>8*thetaR k T i) (timeR T j) j i := by
    intro i
    by_cases h:i.val≤j
    · have hki:i.val<k:=lt_of_le_of_lt h hj
      simp only [idealFactor,if_pos h,lamR,if_pos hki]
      ring
    · simp [idealFactor,h]
  unfold idealProd
  simp_rw [he]
  rw [Finset.prod_mul_distrib,prefix_product sig hj]

lemma scaled_grid_rates {k:ℕ} {T:ℝ} (hT:0<T) :
    PositiveRates (fun i:Fin (k+1)=>8*thetaR k T i) ∧
      (∀ i:Fin (k+1),thetaR k T i/2≤8*thetaR k T i ∧ 8*thetaR k T i≤32*thetaR k T i) := by
  have hpos:∀ i:Fin (k+1),0<thetaR k T i:=by intro i; unfold thetaR; positivity
  exact ⟨fun i=>by linarith [hpos i],fun i=>⟨by linarith [hpos i],by linarith [hpos i]⟩⟩

/-- One integer grid realizes every finite prescribed strict sign pattern.
The proof uses finite factor bounds, not a limit or numerical experiment. -/
theorem crossing_grid {k:ℕ} (_hk:2≤k) (sig:Fin k→Bool) :
  ∃ (lam theta:Fin (k+1)→ℕ) (times:Fin k→ℝ),
    (∀ i,0<lam i ∧ 0<theta i) ∧
    StrictMajorized (fun i=>(lam i:ℝ)) (fun i=>(theta i:ℝ)) ∧
    StrictAnti times ∧ (∀ j,0<times j) ∧
    ∀ j:Fin k, if sig j then cdf (fun i=>(theta i:ℝ)) (8*times j)<cdf (fun i=>(lam i:ℝ)) (times j)
      else cdf (fun i=>(lam i:ℝ)) (times j)<cdf (fun i=>(theta i:ℝ)) (8*times j) := by
  classical
  let sg:ℕ→Bool:=fun i=>if h:i<k then sig ⟨i,h⟩ else false
  let T:ℕ:=128*(k+1)
  have hT:128*((k:ℝ)+1)≤(T:ℝ):=by simp [T]
  have hT1:1<(T:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hTp:0<(T:ℝ):=zero_lt_one.trans hT1
  let th:=thetaR k T
  let lm:=lamR k T (fun i=>(ratioN sg i:ℝ))
  have hr:∀ i<k,2≤(ratioN sg i:ℝ) ∧ (ratioN sg i:ℝ)≤32:=fun i _=>ratioN_bounds sg i
  obtain ⟨hth,hlm,hbd,hmaj⟩:=rates_ok hT hr
  choose L hL using rates_integral T (ratioN sg) hT hr
  let V:Fin (k+1)→ℕ:=fun i=>T^(2*(i.val+1))
  have hV:∀ i,(V i:ℝ)=th i:=by intro i; simp [V,th,thetaR]
  have hL':∀ i,(L i:ℝ)=lm i:=fun i=>(hL i).symm
  have LamEq:(fun i=>(L i:ℝ))=lm:=funext hL'
  have ThetaEq:(fun i=>(V i:ℝ))=th:=funext hV
  refine ⟨L,V,fun j=>timeR T j.val,?_,?_,?_,fun j=>timeR_pos hTp j.val,?_⟩
  · intro i
    constructor
    · exact_mod_cast (show 0<(L i:ℝ) from hL' i ▸ hlm i)
    · exact_mod_cast (show 0<(V i:ℝ) from hV i ▸ hth i)
  · rw [LamEq,ThetaEq]; exact hmaj
  · intro i j hij; exact timeR_anti hT1 hij
  · intro j
    have Hlam:=grid_cdf_bounds (j:=j.val) hT hlm hbd
    obtain ⟨htscaled,hscaled⟩:=scaled_grid_rates (k:=k) hTp
    have Htheta:=grid_cdf_bounds (j:=j.val) hT htscaled hscaled
    have Hideal:=ideal_ratio_grid (T:ℝ) sg j.isLt
    have hpos:0 < idealProd (fun i=>8*th i) (timeR T j.val) j.val:=idealProd_pos htscaled (timeR_pos hTp _)
    have hsign:targetU sg (j.val+1)=(if sig j then 2 else 1/2):=by rw [targetU_succ]; simp [sg,j.isLt]
    change idealProd lm (timeR T j.val) j.val=targetU sg (j.val+1)*idealProd (fun i=>8*th i) (timeR T j.val) j.val at Hideal
    change (3/4:ℝ)*idealProd lm (timeR T j.val) j.val≤cdf lm (timeR T j.val) ∧ _ at Hlam
    change (3/4:ℝ)*idealProd (fun i=>8*th i) (timeR T j.val) j.val≤cdf (fun i=>8*th i) (timeR T j.val) ∧ _ at Htheta
    rw [hsign] at Hideal
    rw [LamEq,ThetaEq,←cdf_scaled th 8]
    split
    · rename_i h; rw [if_pos h] at Hideal
      rw [Hideal] at Hlam
      linarith [Hlam.1,Htheta.2]
    · rename_i h; rw [if_neg h] at Hideal
      rw [Hideal] at Hlam
      linarith [Hlam.2,Htheta.1]
end
end ExpStar
