import Obstruction
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace HardyDev
noncomputable section
open scoped BigOperators

lemma sum_normalized_rpow {n:ℕ}(x:Fin (n+1)→ℝ)(hx:Positive x){y:ℝ}
    (hy:0<y)(p:ℝ):
    (∑i,(x i/y)^p)=(∑i,(x i)^p)/y^p:=by
  simp_rw [Real.div_rpow (hx _).le hy.le,div_eq_mul_inv,←Finset.sum_mul]

lemma affine_sum {n:ℕ}(z:Fin (n+1)→ℝ)(H:(∑i,z i)=(n:ℝ)+1)(q:ℝ):
    (∑i,(1+q*(z i-1)))=(n:ℝ)+1:=by
  have E:(∑i,(z i-1))=0:=by
    rw [Finset.sum_sub_distrib,H]
    simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_succ]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,E,mul_zero,add_zero]
  simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_succ]

lemma tangent_rpow_small {v q:ℝ}(hv:0<v)(hq:0≤q)(hq1:q≤1):
    v^q≤1+q*(v-1):=by
  have H:=rpow_one_add_le_one_add_mul_self (s:=v-1) (by linarith) hq hq1
  rwa [show 1+(v-1)=v by ring] at H

lemma tangent_rpow_neg {v q:ℝ}(hv:0<v)(hq:q≤0):
    1+q*(v-1)≤v^q:=by
  calc
    _≤1+q*Real.log v:=add_le_add_right
      (mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos hv) hq) _
    _≤Real.exp (q*Real.log v):=by simpa [add_comm] using Real.add_one_le_exp (q*Real.log v)
    _=v^q:=by rw [Real.rpow_def_of_pos hv,mul_comm]

/-- A direct kernel proof of the required power-mean ordering, including
the p<0 and p=0 cases, so the final theorem uses no ordering premise. -/
theorem power_ordering : PowerMeanOrdering:=by
  intro p r hr hpr n x hx
  let y:=powerMean r x
  have yp:0<y:=powerMean_pos x hx
  let z:Fin (n+1)→ℝ:=fun i=>(x i/y)^r
  have zp:∀i,0<z i:=fun i=>Real.rpow_pos_of_pos (div_pos (hx i) yp) _
  have N:0<(n:ℝ)+1:=by positivity
  have SumZ:(∑i,z i)=(n:ℝ)+1:=by
    change (∑i,(x i/y)^r)=(n:ℝ)+1
    rw [sum_normalized_rpow x hx yp,powerMean_rpow hr.ne' x hx]
    field_simp [N.ne',(Finset.sum_pos (fun i (_:i∈Finset.univ)=>Real.rpow_pos_of_pos (hx i) r) Finset.univ_nonempty).ne']
  have Zp:∀i:Fin (n+1),(z i)^(p/r)=(x i/y)^p:=by
    intro i
    dsimp [z]
    rw [←Real.rpow_mul (div_nonneg (hx i).le yp.le),show r*(p/r)=p by field_simp [hr.ne']]
  by_cases P:p=0
  · subst p
    have H:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>Real.log_le_sub_one_of_pos (zp i))
    have R:(∑i,(z i-1))=0:=by
      rw [Finset.sum_sub_distrib,SumZ]
      simp [Finset.sum_const,nsmul_eq_mul,Nat.cast_succ]
    rw [R] at H
    have L:∀i:Fin (n+1),Real.log (z i)=r*(Real.log (x i)-Real.log y):=fun i=>by
      dsimp [z]
      rw [Real.log_rpow (div_pos (hx i) yp),Real.log_div (hx i).ne' yp.ne']
    simp_rw [L] at H
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at H
    have S:∑i,Real.log (x i)≤((n:ℝ)+1)*Real.log y:=by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right H hr)
    change powerMean 0 x≤y
    simp only [powerMean,if_pos rfl]
    rw [←Real.exp_log yp]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ N).mpr (by simpa [mul_comm] using S))
  by_cases Pp:0<p
  · have L:∀i:Fin (n+1),(x i/y)^p≤1+(p/r)*(z i-1):=fun i=>by
      rw [←Zp i]
      exact tangent_rpow_small (zp i) (div_nonneg Pp.le hr.le) ((div_le_one hr).mpr hpr)
    have S:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>L i)
    rw [affine_sum z SumZ (p/r),sum_normalized_rpow x hx yp] at S
    have H:((∑i,(x i)^p)/((n:ℝ)+1))≤y^p:=by
      have E:∑i,(x i)^p≤((n:ℝ)+1)*y^p:=(div_le_iff₀ (Real.rpow_pos_of_pos yp _)).mp S
      exact (div_le_iff₀ N).mpr (by simpa [mul_comm] using E)
    rw [←powerMean_rpow P x hx] at H
    exact (Real.rpow_le_rpow_iff (powerMean_pos x hx).le yp.le Pp).mp H
  · have Pn:p<0:=lt_of_le_of_ne (le_of_not_gt Pp) P
    have L:∀i:Fin (n+1),1+(p/r)*(z i-1)≤(x i/y)^p:=fun i=>by
      rw [←Zp i]
      exact tangent_rpow_neg (zp i) (div_nonpos_of_nonpos_of_nonneg Pn.le hr.le)
    have S:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>L i)
    rw [affine_sum z SumZ (p/r),sum_normalized_rpow x hx yp] at S
    have H:y^p≤((∑i,(x i)^p)/((n:ℝ)+1)):=by
      have E:((n:ℝ)+1)*y^p≤∑i,(x i)^p:=(le_div_iff₀ (Real.rpow_pos_of_pos yp _)).mp S
      exact (le_div_iff₀ N).mpr (by simpa [mul_comm] using E)
    rw [←powerMean_rpow P x hx] at H
    exact (Real.rpow_le_rpow_iff_of_neg yp (powerMean_pos x hx) Pn).mp H

end
end HardyDev
