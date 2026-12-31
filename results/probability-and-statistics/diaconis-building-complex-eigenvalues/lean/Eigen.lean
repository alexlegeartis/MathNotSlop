import Krylov
import Quadratic

namespace DB
open Function Finset
noncomputable section
set_option maxHeartbeats 0

def coef3 (z:ℂ) := z-6
def coef2 (z:ℂ) := z^2-6*z+8
def coef1 (z:ℂ) := z^3-6*z^2+8*z+4
def coef0 (z:ℂ) := z^4-6*z^3+8*z^2+4*z-7

/-- Apply the quotient Q(X)/(X-z) to v. -/
def eigen (z:ℂ) : EState→ℂ :=
  cCol 4 + (fun i=>coef3 z*cCol 3 i) + (fun i=>coef2 z*cCol 2 i) +
    (fun i=>coef1 z*cCol 1 i) + (fun i=>coef0 z*cCol 0 i)

theorem M_col0 (i:EState) : M (cCol 0) i=cCol 1 i:=M_col 0 i
theorem M_col1 (i:EState) : M (cCol 1) i=cCol 2 i:=M_col 1 i
theorem M_col2 (i:EState) : M (cCol 2) i=cCol 3 i:=M_col 2 i
theorem M_col3 (i:EState) : M (cCol 3) i=cCol 4 i:=M_col 3 i
theorem M_col4 (i:EState) : M (cCol 4) i=cCol 5 i:=M_col 4 i

theorem eigen_eq (z:ℂ) (hz:Q z=0) (i:EState) : M (eigen z) i=z*eigen z i := by
  unfold eigen
  rw [M_add,M_add,M_add,M_add,M_smul,M_smul,M_smul,M_smul,M_col4,M_col3,M_col2,M_col1,M_col0]
  simp only [Pi.add_apply,coef3,coef2,coef1,coef0]
  unfold Q at hz
  linear_combination col_quintic i - cCol 0 i * hz

theorem dual4_col0 : dualEval 4 (cCol 0)=0:=by simpa using dualEval_col 4 0
theorem dual4_col1 : dualEval 4 (cCol 1)=0:=by simpa using dualEval_col 4 1
theorem dual4_col2 : dualEval 4 (cCol 2)=0:=by simpa using dualEval_col 4 2
theorem dual4_col3 : dualEval 4 (cCol 3)=0:=by simpa using dualEval_col 4 3
theorem dual4_col4 : dualEval 4 (cCol 4)=76:=by simpa using dualEval_col 4 4

theorem eigen_dual (z:ℂ) : dualEval 4 (eigen z)=76 := by
  unfold eigen
  rw [dualEval_add,dualEval_add,dualEval_add,dualEval_add,dualEval_smul,dualEval_smul,
    dualEval_smul,dualEval_smul,dual4_col4,dual4_col3,dual4_col2,dual4_col1,dual4_col0]
  ring

theorem eigen_ne (z:ℂ) : eigen z≠0 := by
  intro h
  have he:=eigen_dual z
  rw [h] at he
  simp [dualEval] at he

def fullM (g:State→ℂ) (i:State) : ℂ := ∑c:Choice,g (fpr i c)

def extendEigen (z:ℂ) (i:State) : ℂ := z⁻¹*(∑c:Choice,eigen z (eOf i c))

theorem extend_restrict {z:ℂ} (hz:Q z=0) (hn:z≠0) (i:EState) :
    extendEigen z (fein i)=eigen z i := by
  unfold extendEigen
  simp only [support_projection]
  change z⁻¹*M (eigen z) i=_
  rw [eigen_eq _ hz,←mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem extendEigen_ne {z:ℂ} (hz:Q z=0) (hn:z≠0) : extendEigen z≠0 := by
  intro h
  apply eigen_ne z
  funext i
  rw [←extend_restrict hz hn i,h]
  rfl

theorem full_eigen_eq {z:ℂ} (hz:Q z=0) (hn:z≠0) (i:State) :
    fullM (extendEigen z) i=z*extendEigen z i := by
  unfold fullM
  have he:(∑c:Choice,extendEigen z (fpr i c))=∑c:Choice,eigen z (eOf i c):=by
    apply sum_congr rfl
    intro c _
    rw [←eOf_spec,extend_restrict hz hn]
  rw [he,extendEigen,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

/-- Row stochastic matrix for the four chosen vertex projections. -/
def chosenMatrix (i j:State) : ℝ := ((∑ c:Choice,if fpr i c=j then (1:ℝ) else 0))/4

def RowStochastic {ι:Type*} [Fintype ι] (A:ι→ι→ℝ) : Prop :=
  (∀ i j,0≤A i j) ∧ ∀ i, ∑j,A i j=1

def HasNonrealEigen {ι:Type*} [Fintype ι] (A:ι→ι→ℝ) : Prop :=
  ∃ z:ℂ,z.im≠0 ∧ ∃ g:ι→ℂ,g≠0 ∧ ∀i,(∑j,(A i j:ℂ)*g j)=z*g i

theorem chosen_stochastic : RowStochastic chosenMatrix := by
  classical
  constructor
  · intro i j
    unfold chosenMatrix
    positivity
  · intro i
    unfold chosenMatrix
    rw [←sum_div,sum_comm]
    simp

theorem chosen_action (g:State→ℂ) (i:State) :
    (∑j,(chosenMatrix i j:ℂ)*g j)=fullM g i/4 := by
  classical
  unfold chosenMatrix fullM
  push_cast
  simp only [div_mul_eq_mul_div,sum_mul]
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro c hc
  simp [apply_ite,ite_mul]

theorem chosen_nonreal : HasNonrealEigen chosenMatrix := by
  obtain ⟨z,hzi,hz⟩:=exists_nonreal_direct
  have hn:z≠0:=by intro he; simp [he] at hzi
  have him:(z/4).im≠0:=by
    rw [show (4:ℂ)=(4:ℝ) from by norm_num,Complex.div_ofReal_im]
    exact div_ne_zero hzi (by norm_num)
  refine ⟨z/4,him,extendEigen z,extendEigen_ne hz hn,?_⟩
  intro i
  rw [chosen_action,full_eigen_eq hz hn]
  ring

end
end DB
