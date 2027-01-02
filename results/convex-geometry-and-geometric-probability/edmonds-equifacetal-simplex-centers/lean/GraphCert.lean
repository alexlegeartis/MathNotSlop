import GraphCertData
open Matrix Finset
namespace Edmonds.Cert
lemma az_sym (i j : J) : az i j=az j i := by
  fin_cases i <;> fin_cases j <;> decide
lemma az_loop (i : J) : az i i=0 := by fin_cases i <;> decide
lemma az_bin (i j : J) : az i j=0 ∨ az i j=1 := by fin_cases i <;> fin_cases j <;> decide
lemma az_row (i : J) : ∑ j,az i j=5 := by fin_cases i <;> decide
lemma tab_zero : tab 0=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide
lemma tab_step (n : Fin 6) : tab n.succ=tab n.castSucc*az := by
  ext i j
  revert j
  fin_cases n <;> fin_cases i <;> decide
lemma tab_pow (n : Fin 7) : tab n=az^(n:ℕ) := by
  induction n using Fin.induction with
  | zero => simpa using tab_zero
  | succ n ih =>
    rw [tab_step,ih]
    simp [pow_succ]
lemma tab_poly : tab 6=tab 5+21 • tab 4+11 • tab 3-68 • tab 2-60 • tab 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide
lemma tab_diag0 (n : Fin 6) (i : J) : tab n.castSucc i i=tab n.castSucc 0 0 := by
  fin_cases n <;> fin_cases i <;> decide
lemma tab_diag (n : Fin 6) (i j : J) : tab n.castSucc i i=tab n.castSucc j j :=
  (tab_diag0 n i).trans (tab_diag0 n j).symm
lemma az_poly : az^6=az^5+21 • az^4+11 • az^3-68 • az^2-60 • az := by
  have H := tab_poly
  simp only [tab_pow] at H
  change az^6=az^5+21 • az^4+11 • az^3-68 • az^2-60 • az^1 at H
  simpa only [pow_one] using H
lemma az_walk (n : ℕ) (i j : J) : (az^n) i i=(az^n) j j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<6
    · have H := tab_diag ⟨n,hn⟩ i j
      simpa only [tab_pow,Fin.val_castSucc] using H
    · let m := n-6
      have hm : n=m+6 := by omega
      have E : az^n=az^(m+5)+21 • az^(m+4)+11 • az^(m+3)-68 • az^(m+2)-60 • az^(m+1) := by
        calc
          _ = az^m*az^6 := by rw [←pow_add,←hm]
          _ = _ := by
            rw [az_poly]
            simp only [mul_add,mul_sub,mul_smul_comm,←pow_add,←pow_succ]
      rw [E]
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,ih (m+5) (by omega),ih (m+4) (by omega),
        ih (m+3) (by omega),ih (m+2) (by omega),ih (m+1) (by omega)]
lemma clique : az 1 4=1 ∧ az 1 7=1 ∧ az 1 11=1 ∧ az 4 7=1 ∧ az 4 11=1 ∧ az 7 11=1 := by decide
lemma neighbor0 (a : J) : az 0 a=1 → a=3 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
  fin_cases a <;> decide
lemma no_clique0 (a b c : J) :
    ¬(a≠b ∧ a≠c ∧ b≠c ∧ az 0 a=1 ∧ az 0 b=1 ∧ az 0 c=1 ∧ az a b=1 ∧ az a c=1 ∧ az b c=1) := by
  intro h
  have ha := neighbor0 a h.2.2.2.1
  have hb := neighbor0 b h.2.2.2.2.1
  have hc := neighbor0 c h.2.2.2.2.2.1
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide
end Edmonds.Cert
