import Krylov

namespace DB
open Finset
noncomputable section

/-- All five original Krylov columns are independent:
the checked dual integer matrix recovers their coefficients. -/
theorem krylov_coeffs_unique (a:Fin 5→ℂ)
    (h:∀ i:EState,(∑j:Fin 5,a j*cCol j.castSucc i)=0) : ∀j,a j=0 := by
  intro k
  have he:dualEval k (fun i=>∑j:Fin 5,a j*cCol j.castSucc i)=0:=by
    simp [dualEval,h]
  have hlin:dualEval k (fun i=>∑j:Fin 5,a j*cCol j.castSucc i)=
      ∑j:Fin 5,a j*dualEval k (cCol j.castSucc):=by
    unfold dualEval
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  rw [hlin] at he
  simp only [dualEval_col,mul_ite,mul_zero] at he
  have he':(∑j:Fin 5,if j=k then a j*76 else 0)=0:=by
    simpa only [eq_comm] using he
  have hk:a k*76=0:=by simpa using he'
  exact (mul_eq_zero.mp hk).resolve_right (by norm_num)

end
end DB
