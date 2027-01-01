import MeasurePoly
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
open MeasureTheory Set Polynomial Finset
namespace JacobiQuad
noncomputable section
open Classical

def chooseR (x : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ range k, (x-(j:ℝ)))/(k.factorial:ℝ)

/-- DLMF 18.5.8 evaluated at x=1-2t, with alpha=A-1,beta=B-1. -/
def shifted (A B : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n+1), C (chooseR ((n:ℝ)+A-1) k * chooseR ((n:ℝ)+B-1) (n-k)) *
    (-X)^(n-k) * (1-X)^k

/-- Established Jacobi/Gaussian facts. The roots are those of the explicit
shifted Jacobi polynomial above, and all exactness identities use the actual beta measure. -/
structure JacobiData (A B : ℝ) (n : ℕ) where
  p : Finset ℝ
  q : Finset ℝ
  p_card : p.card=n
  q_card : q.card=n-1
  disjoint : Disjoint p q
  p_in : ∀ x∈p, x∈Ioo (0:ℝ) 1
  q_in : ∀ x∈q, x∈Ioo (0:ℝ) 1
  p_factor : ∃ c : ℝ, c≠0 ∧ shifted A B n=C c * rp p
  q_factor : ∃ c : ℝ, c≠0 ∧ shifted (A+1) (B+1) (n-1)=C c * rp q
  deriv : (rp p).derivative=C (n:ℝ)*rp q
  ode : ∀ x : ℝ, h x * (rp p).derivative.derivative.eval x +
    (A-(A+B)*x) * (rp p).derivative.eval x +
    (n:ℝ)*((n:ℝ)+A+B-1)*(rp p).eval x=0
  gp : Gauss (mu A B) p
  gq : 2≤n → Gauss (mu (A+1) (B+1)) q

structure JacobiFacts : Prop where
  data : ∀ (A B : ℝ) (n : ℕ), 0<A → 0<B → 1≤n → Nonempty (JacobiData A B n)

namespace JacobiData
variable {A B : ℝ} {n : ℕ} (J : JacobiData A B n)

def nodes : Finset ℝ := J.p ∪ J.q
lemma nodes_card (hn : 1≤n) : J.nodes.card=2*n-1 := by
  rw [nodes,Finset.card_union_of_disjoint J.disjoint,J.p_card,J.q_card]
  omega
lemma nodes_in : ∀ x∈J.nodes, x∈Ioo (0:ℝ) 1 := by
  intro x hx
  rcases Finset.mem_union.mp hx with hp|hq
  · exact J.p_in _ hp
  · exact J.q_in _ hq
lemma p_mem (x : ℝ) : x∈J.p ↔ (shifted A B n).eval x=0 := by
  obtain ⟨c,hc,h⟩ := J.p_factor
  rw [h,eval_mul,eval_C,mul_eq_zero,or_iff_right hc,rp_eval_zero_iff]
lemma q_mem (x : ℝ) : x∈J.q ↔ (shifted (A+1) (B+1) (n-1)).eval x=0 := by
  obtain ⟨c,hc,h⟩ := J.q_factor
  rw [h,eval_mul,eval_C,mul_eq_zero,or_iff_right hc,rp_eval_zero_iff]
lemma q_deriv_mem (hn : 1≤n) (x : ℝ) : x∈J.q ↔ (rp J.p).derivative.eval x=0 := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  rw [J.deriv,eval_mul,eval_C,mul_eq_zero,or_iff_right hn',rp_eval_zero_iff]

lemma p_denom (hn : 1≤n) {v : ℝ} (hv : v∈J.p) :
    0<(cardP J.nodes v).eval v := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hq : v∉J.q := fun hq=>Finset.disjoint_left.mp J.disjoint hv hq
  have H := derivative_rp_at hv
  rw [J.deriv,eval_mul,eval_C] at H
  rw [nodes,cardP_left J.disjoint hv,eval_mul,← H]
  have e : (n:ℝ)*(rp J.q).eval v*(rp J.q).eval v = (n:ℝ)*((rp J.q).eval v)^2 := by ring
  rw [e]
  exact mul_pos hn' (sq_pos_of_ne_zero (fun hh=>hq ((rp_eval_zero_iff _ _).mp hh)))

lemma q_denom (ha : 0<A) (hb : 0<B) (hn : 1≤n) {v : ℝ} (hv : v∈J.q) :
    (cardP J.nodes v).eval v<0 := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : v∉J.p := fun hp=>Finset.disjoint_left.mp J.disjoint hp hv
  have nP : (rp J.p).eval v≠0 := fun hh=>hp ((rp_eval_zero_iff _ _).mp hh)
  have hq : (rp J.q).eval v=0 := (rp_eval_zero_iff _ _).mpr hv
  have hQ : (rp J.p).derivative.eval v=0 := (J.q_deriv_mem hn v).mp hv
  have hdQ : (rp J.p).derivative.derivative.eval v = (n:ℝ)*(cardP J.q v).eval v := by
    rw [J.deriv,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C,derivative_rp_at hv]
  have E := J.ode v
  rw [hQ,mul_zero,add_zero,hdQ] at E
  have hp2 := sq_pos_of_ne_zero nP
  have hcoef : 0<(n:ℝ)*((n:ℝ)+A+B-1) := mul_pos (by linarith) (by linarith)
  have H : h v*(n:ℝ)*((rp J.p).eval v*(cardP J.q v).eval v)
      = -((n:ℝ)*((n:ℝ)+A+B-1)*((rp J.p).eval v)^2) := by
    linear_combination (rp J.p).eval v * E
  have hh : 0<h v*(n:ℝ) := mul_pos (h_pos (J.q_in _ hv)) (by linarith)
  rw [nodes,cardP_right J.disjoint hv,eval_mul]
  exact neg_of_mul_neg_right (by rw [H]; exact neg_neg_of_pos (mul_pos hcoef hp2)) hh.le

lemma p_weight_deg (hn : 1≤n) {v : ℝ} (hv : v∈J.p) :
    (cardP J.nodes v).natDegree=2*J.q.card := by
  rw [cardP_deg (show v∈J.nodes from Finset.mem_union_left _ hv),J.nodes_card hn,J.q_card]
  omega
lemma q_aug_deg (hn : 1≤n) {v : ℝ} (hv : v∈J.q) :
    (aug J.nodes v).natDegree=2*J.p.card := by
  rw [aug_deg (show v∈J.nodes from Finset.mem_union_right _ hv),J.nodes_card hn,J.p_card]
  omega
lemma nodes_even (hn : 1≤n) {v : ℝ} (hv : v∈J.nodes) :
    Even (J.nodes.erase v).card := by
  rw [Finset.card_erase_of_mem hv,J.nodes_card hn]
  exact ⟨n-1,by omega⟩
lemma p_zero_q {v : ℝ} (hv : v∈J.p) : ∀ r∈J.q, (cardP J.nodes v).eval r=0 := by
  intro r hr
  exact cardP_at_other (Finset.mem_union_right _ hr) (fun e=>Finset.disjoint_left.mp J.disjoint (e.symm ▸ hv) hr)
lemma q_zero_p {v : ℝ} (hv : v∈J.q) : ∀ r∈J.p, (cardP J.nodes v).eval r=0 := by
  intro r hr
  exact cardP_at_other (Finset.mem_union_left _ hr) (fun e=>Finset.disjoint_left.mp J.disjoint hr (e.symm ▸ hv))

end JacobiData
end
end JacobiQuad
