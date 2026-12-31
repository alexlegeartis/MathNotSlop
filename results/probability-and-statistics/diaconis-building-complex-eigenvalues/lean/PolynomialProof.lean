import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace DB
open Polynomial
noncomputable section

def Q {R:Type*} [Ring R] (x:R) : R :=
  x^5-6*x^4+8*x^3+4*x^2-7*x+2

def pR : ℝ[X] := Q X
def pC : ℂ[X] := pR.map Complex.ofRealHom

theorem eval_pR (x:ℝ) : pR.eval x=Q x := by simp [pR,Q]

theorem eval_pC (z:ℂ) : pC.eval z=Q z := by simp [pC,pR,Q]

theorem deg_pR : pR.natDegree=5 := by
  unfold pR Q
  compute_degree!

theorem deg_pC : pC.natDegree=5 := by
  rw [pC,natDegree_map_eq_of_injective Complex.ofReal_injective,deg_pR]

theorem pC_ne : pC≠0 := by intro h; have hd:=deg_pC; rw [h,natDegree_zero] at hd; omega

/-- VI support 13:42: classical Laguerre inequality via product rule,
avoiding logarithmic derivatives even at real roots. -/
def laguerre (p:ℝ[X]) (x:ℝ) : ℝ :=
  (p.derivative.eval x)^2-p.eval x*(p.derivative.derivative.eval x)

theorem laguerre_mul (p q:ℝ[X]) (x:ℝ) :
    laguerre (p*q) x=(q.eval x)^2*laguerre p x+(p.eval x)^2*laguerre q x := by
  simp only [laguerre,derivative_mul,derivative_add,eval_mul,eval_add]
  ring

theorem laguerre_linear (a x:ℝ) : laguerre (X-C a) x=1 := by simp [laguerre]

theorem laguerre_factors (c x:ℝ) (rs:Multiset ℝ) :
    0≤laguerre (C c*(rs.map (fun a=>X-C a)).prod) x := by
  induction rs using Multiset.induction_on with
  | empty => simp [laguerre]
  | cons a rs ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    rw [←mul_assoc,mul_comm (C c),mul_assoc,laguerre_mul,laguerre_linear]
    exact add_nonneg (mul_nonneg (sq_nonneg _) zero_le_one) (mul_nonneg (sq_nonneg _) ih)

theorem laguerre_splits {p:ℝ[X]} (h:p.Splits) (x:ℝ) : 0≤laguerre p x := by
  rw [h.eq_prod_roots]
  exact laguerre_factors _ _ _

theorem laguerre_negative : laguerre pR (1/2) = -(635:ℝ)/256 := by
  norm_num [laguerre,pR,Q,derivative_sub,derivative_add,derivative_mul,derivative_pow]

/-- V support 13:50: three disjoint strict sign-change intervals. -/
theorem three_real : ∃ a b c : ℝ, a < b ∧ b < c ∧ Q a = 0 ∧ Q b = 0 ∧ Q c = 0 := by
  have hc : Continuous (Q (R:=ℝ)) := by unfold Q; fun_prop
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 0)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (Q (-1)) (Q 0) by norm_num [Q])
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc' (by norm_num : (2:ℝ) ≤ 3)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (Q 3) (Q 2) by norm_num [Q])
  obtain ⟨c,hc',ec⟩ := intermediate_value_Icc (by norm_num : (7/2:ℝ) ≤ 5)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (Q (7/2)) (Q 5) by norm_num [Q])
  exact ⟨a,b,c,lt_of_le_of_lt ha.2 (lt_of_lt_of_le (by norm_num) hb.1),
    lt_of_le_of_lt hb.2 (lt_of_lt_of_le (by norm_num) hc'.1),ea,eb,ec⟩

theorem conj_root {z:ℂ} (h:Q z=0) : Q (star z)=0 := by
  have hh:=congrArg (star : ℂ→ℂ) h
  simpa [Q,star_sub,star_add,star_mul,star_pow,mul_comm] using hh

theorem real_to_complex_root {x:ℝ} (h:Q x=0) : Q (x:ℂ)=0 := by
  unfold Q at h ⊢
  exact_mod_cast h

/-- Precisely five distinct complex roots (and exactly three real),
certifying also the root-count claim of the original Sturm argument. -/
theorem quintic_five_distinct (h:∃z:ℂ,z.im≠0∧Q z=0) :
    ∃ a b c:ℝ, ∃ z:ℂ, a<b ∧ b<c ∧ z.im≠0 ∧
      Q a=0 ∧ Q b=0 ∧ Q c=0 ∧ Q z=0 ∧ Q (star z)=0 ∧
      (∀ w:ℂ,Q w=0→w=(a:ℂ)∨w=(b:ℂ)∨w=(c:ℂ)∨w=z∨w=star z) ∧
      pC.roots.Nodup := by
  classical
  obtain ⟨a,b,c,hab,hbc,ha,hb,hc⟩:=three_real
  obtain ⟨z,hzi,hz⟩:=h
  have hzc:=conj_root hz
  have hab':(a:ℂ)≠(b:ℂ):=by exact_mod_cast hab.ne
  have hac':(a:ℂ)≠(c:ℂ):=by exact_mod_cast (hab.trans hbc).ne
  have hbc':(b:ℂ)≠(c:ℂ):=by exact_mod_cast hbc.ne
  have hzr:∀t:ℝ,(t:ℂ)≠z:=by intro t he; exact hzi (by simpa using congrArg Complex.im he.symm)
  have hzcr:∀t:ℝ,(t:ℂ)≠star z:=by
    intro t he
    have hh:=congrArg Complex.im he
    simp at hh
    exact hzi (by linarith)
  have hzneq:z≠star z:=by
    intro he
    have hh:=congrArg Complex.im he
    simp at hh
    exact hzi (by linarith)
  let S:Finset ℂ:={ (a:ℂ),(b:ℂ),(c:ℂ),z,star z }
  have hcard:S.card=5:=by
    unfold S
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
    all_goals first | decide | simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; aesop
  have hmem:∀ w∈S,w∈pC.roots.toFinset:=by
    intro w hw
    rw [Multiset.mem_toFinset,mem_roots pC_ne]
    change pC.eval w=0
    rw [eval_pC]
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact real_to_complex_root ha
    · exact real_to_complex_root hb
    · exact real_to_complex_root hc
    · exact hz
    · exact hzc
  have hle:pC.roots.toFinset.card≤5:=(Multiset.toFinset_card_le _).trans (by simpa [deg_pC] using card_roots' pC)
  have hEq:S=pC.roots.toFinset:=Finset.eq_of_subset_of_card_le hmem (by rw [hcard]; exact hle)
  have hRoots:pC.roots.Nodup:=by
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    have hc':pC.roots.toFinset.card=5:=by rw [←hEq,hcard]
    have hl:5≤pC.roots.card:=hc'.symm ▸ Multiset.toFinset_card_le _
    have hu:pC.roots.card≤5:=by simpa [deg_pC] using card_roots' pC
    omega
  refine ⟨a,b,c,z,hab,hbc,hzi,ha,hb,hc,hz,hzc,?_,hRoots⟩
  intro w hw
  have hh:w∈pC.roots.toFinset:=by
    rw [Multiset.mem_toFinset,mem_roots pC_ne]; change pC.eval w=0; rwa [eval_pC]
  rw [←hEq] at hh
  simpa [S] using hh

end
end DB
