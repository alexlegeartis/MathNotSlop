import FinModel
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

def pairAgreeBit (s : Pair) : Bool := decide (s.1=s.2)

def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

theorem pair_agreement_law (p : ℝ) :
    pushWeight (pairWeight p) pairAgreeBit=bernoulliWeight p := by
  classical
  funext b
  unfold pushWeight mass
  rw [Fintype.sum_prod_type]
  cases b <;> simp [pairAgreeBit,pairWeight,bernoulliWeight]
  ring

/-- All agreements are independent Bernoulli(p), as a literal
distributional identity on their entire vector. -/
theorem agreement_law (m : ℕ) (p : ℝ) :
    pushWeight (law m p) (fun x r=>pairAgreeBit (x r)) =
      productWeight (fun _ : Fin m=>bernoulliWeight p) := by
  funext z
  rw [law,product_fiber (fun _ : Fin m=>pairWeight p) (fun _ : Fin m=>pairAgreeBit),pair_agreement_law]

theorem law_append (m k : ℕ) (p : ℝ) (u : BlockWord m) (v : BlockWord k) :
    law (m+k) p (Fin.append u v)=law m p u*law k p v := by
  unfold law productWeight
  rw [Fin.prod_univ_add]
  simp [Fin.append_left,Fin.append_right]

/-- Every longer block law restricts to the same shorter block law:
the compatible finite-dimensional laws of fixed iid pairs. -/
theorem law_projective (m k : ℕ) {p : ℝ} (hp : 0≤p) (hp1 : p≤1) :
    pushWeight (law (m+k) p) (fun x i=>x (Fin.castAdd k i))=law m p := by
  classical
  funext u
  unfold pushWeight mass
  calc
    _ = ∑z : BlockWord m × BlockWord k, if z.1=u then law m p z.1*law k p z.2 else 0 := by
      symm
      apply Fintype.sum_equiv (Fin.appendEquiv (α:=Pair) m k)
      intro z
      simp only [Set.mem_ofPred_eq]
      rw [show (Fin.appendEquiv (α:=Pair) m k) z=Fin.append z.1 z.2 from rfl,law_append]
      simp only [Fin.append_left]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have H (v : BlockWord m) : (∑w : BlockWord k, if v=u then law m p v*law k p w else 0)=
          if v=u then law m p v else 0 := by
        by_cases h : v=u <;> simp [h,←Finset.mul_sum,(law_valid k hp hp1).2]
      simp_rw [H]
      simp

theorem finite_mu_projective (m k : ℕ) :
    pushWeight (mu (m+k)) (fun x i=>x (Fin.castAdd k i))=mu m :=
  law_projective m k (by norm_num) (by norm_num)

theorem fin_nu_uniform (m : ℕ) (y : FinWord (2*m)) :
    finNu m y=(1/2:ℝ)^(2*m) := by
  change nu m ((wordEquiv m).symm y)=_
  rw [nu_uniform,pow_mul]
  norm_num

def finScore {m : ℕ} (y : FinWord (2*m)) : ℝ :=
  ∑r : Fin m,if y (coordEquiv m (r,false))=y (coordEquiv m (r,true)) then 1 else 0

theorem fin_score_explicit {m : ℕ} (y : FinWord (2*m)) :
    score ((wordEquiv m).symm y)=finScore (m:=m) y := rfl

theorem fin_phi_explicit {m : ℕ} (y : FinWord (2*m)) :
    finPhi (m:=m) y=max (finScore (m:=m) y-5*(m:ℝ)/8) 0 := rfl

theorem fin_event_explicit (m : ℕ) :
    finEvent m={y | 5*(m:ℝ)/8≤finScore (m:=m) y} := rfl

end
end Kontorovich
